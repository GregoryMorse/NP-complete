"""Small functional Boolean circuit emitter with unique CNF extensions.

Keep raw clauses, including repeated constants, for exact accounting. No truth
assignment is searched while constructing an instance.
"""

from .model import CNF


class CircuitCNF:
    def __init__(self,inputs,*,width_three=False,constant=True):
        if type(inputs) is not int or inputs<0:raise ValueError('nonnegative integer input dimension required')
        self.inputs=inputs
        self.next_variable=inputs+1
        self.clauses=[]
        self.gates=[]
        self.width_three=width_three
        self.false=self.fresh() if constant else None
        if constant:self.clause((-self.false,))

    def fresh(self):
        value=self.next_variable
        self.next_variable+=1
        return value

    def clause(self,literals):
        literals=tuple(literals)
        if not self.width_three or len(literals)<=3:
            self.clauses.append(literals)
            return
        prefix=literals[0]
        for literal in literals[1:-2]:
            prefix=self.or_gate((prefix,literal))
        self.clauses.append((prefix,literals[-2],literals[-1]))

    def or_gate(self,inputs):
        inputs=tuple(inputs)
        if not inputs:
            if self.false is None:raise ValueError("empty OR requires a constant")
            return self.false
        output=self.fresh()
        self.gates.append((output,"or",inputs))
        self.clause(inputs+(-output,))
        for literal in inputs:self.clause((-literal,output))
        return output

    def and_gate(self,left,right):
        output=self.fresh()
        self.gates.append((output,"and",(left,right)))
        self.clause((-left,-right,output))
        self.clause((left,-output))
        self.clause((right,-output))
        return output

    def xor_gate(self,left,right):
        output=self.fresh()
        self.gates.append((output,"xor",(left,right)))
        for clause in ((left,right,-output),(-left,-right,-output),
                       (left,-right,output),(-left,right,output)):
            self.clause(clause)
        return output

    def full_adder(self,left,right,carry,*,encoding='joint'):
        if encoding=='joint':
            from .encodings.full_adder import emit
            return emit(self,left,right,carry)
        if encoding!='gates':raise ValueError('unknown full-adder encoding')
        from .encodings.cell_inputs import validate
        validate(self,(left,right,carry))
        parity=self.xor_gate(left,right)
        sum_bit=self.xor_gate(parity,carry)
        generated=self.and_gate(left,right)
        propagated=self.and_gate(parity,carry)
        return sum_bit,self.or_gate((generated,propagated))

    def half_adder(self,left,right):
        from .encodings.half_adder import emit
        return emit(self,left,right)

    def sum_bit(self,left,right,carry):
        from .encodings.sum_bit import emit
        return emit(self,left,right,carry)

    def add_words(self,left,right,*,encoding='joint'):
        left,right=tuple(left),tuple(right)
        if len(left)!=len(right):raise ValueError("equal word widths required")
        if encoding not in ('joint','gates'):raise ValueError('unknown full-adder encoding')
        from .encodings.cell_inputs import validate
        validate(self,left+right)
        if left:
            if self.false is None:raise ValueError('word addition requires a false constant')
            validate(self,(self.false,))
        carry=self.false
        result=[]
        for a,b in zip(left,right):
            sum_bit,carry=self.full_adder(a,b,carry,encoding=encoding)
            result.append(sum_bit)
        return tuple(result)

    def add_words_modular(self,left,right):
        from .encodings.modular_words import emit
        return emit(self,left,right)

    def at_most_constant(self,word,bound):
        word=tuple(word)
        if type(bound) is not int or not 0<=bound<(1 << len(word)):
            raise ValueError("integer comparison constant outside word range")
        from .encodings.cell_inputs import validate
        validate(self,word)
        if not word:return
        if self.false is None:raise ValueError('word comparison requires a false constant')
        validate(self,(self.false,))
        equal=-self.false
        for bit in reversed(range(len(word))):
            digit=bool(bound & (1 << bit))
            if not digit:self.clause((-equal,-word[bit]))
            if bit:
                equal=self.and_gate(equal,word[bit] if digit else -word[bit])

    def exactly_two(self,inputs,*,encoding):
        inputs=tuple(inputs)
        d=len(inputs)
        if d<2:
            self.clause(())
        elif encoding=="direct":
            from itertools import combinations
            for omitted in range(d):self.clause(inputs[:omitted]+inputs[omitted+1:])
            for triple in combinations(inputs,3):self.clause(tuple(-x for x in triple))
        elif encoding=="counter":
            if d==2:
                for literal in inputs:self.clause((literal,))
                return
            one=self.or_gate(inputs[:2])
            two=self.and_gate(*inputs[:2])
            for i,literal in enumerate(inputs[2:],2):
                self.clause((-two,-literal))
                pair=self.and_gate(one,literal)
                two=self.or_gate((two,pair))
                if i<d-1:one=self.or_gate((one,literal))
            self.clause((two,))
        else:raise ValueError("unknown exact-two encoding")

    def finish(self):
        return CNF(self.next_variable-1,tuple(self.clauses))

    def evaluate(self,inputs):
        if len(inputs)!=self.inputs or any(type(x) is not bool for x in inputs):
            raise ValueError("full Boolean input assignment required")
        values=list(inputs)+([False] if self.false is not None else [])
        for output,kind,literals in self.gates:
            arguments=[values[abs(lit)-1] == (lit>0) for lit in literals]
            if kind=='or':value=any(arguments)
            elif kind=='and':value=all(arguments)
            elif kind=='xor':value=arguments[0]!=arguments[1]
            elif kind=='majority':value=sum(arguments)>=2
            else:raise AssertionError('unknown functional gate kind')
            if output!=len(values)+1:raise AssertionError("gate emission order invariant failed")
            values.append(value)
        return tuple(values)
