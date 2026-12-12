"""Exact bit convolution using a radix-two finite-field transform."""

from .cell_inputs import validate
from .logic import Logic


# Prime fields and primitive roots. The field must also exceed every raw
# coefficient, so one modulus suffices and reconstruction needs no CRT.
_FIELDS = ((3, 2), (5, 2), (17, 3), (257, 3))
MAX_NTT_LENGTH = 64


class _Field:
    def __init__(self, logic, prime):
        self.logic = logic
        self.prime = prime
        self.width = prime.bit_length()
        self.zero = self.constant(0)

    def constant(self, value, width=None):
        if width is None:
            width = self.width
        return tuple(self.logic.true if value >> bit & 1 else self.logic.false for bit in range(width))

    def select(self, select, yes, no):
        if select == self.logic.true:
            return yes
        if select == self.logic.false:
            return no
        return tuple(self.logic.or_(self.logic.and_(select, a), self.logic.and_(-select, b))
                     if a != b else a for a, b in zip(yes, no, strict=True))

    def add(self, left, right):
        if left == self.zero:
            return right
        if right == self.zero:
            return left
        add_words = self.logic.c.add_words_modular
        zero = self.logic.false
        total = add_words((*left, zero), (*right, zero))
        # total - prime lies between -prime and prime - 2.
        difference = add_words(total, self.constant(-self.prime, self.width + 1))
        return self.select(difference[-1], total[:-1], difference[:-1])

    def subtract(self, left, right):
        if right == self.zero:
            return left
        if left == right:
            return self.zero
        add_words = self.logic.c.add_words_modular
        complement = tuple(-bit for bit in (*right, self.logic.false))
        difference = add_words(add_words((*left, self.logic.false), complement),
                               self.constant(1, self.width + 1))
        adjusted = add_words(difference[:-1], self.constant(self.prime))
        return self.select(difference[-1], adjusted, difference[:-1])

    def scale(self, word, multiplier):
        if multiplier == 1:
            return word
        total = self.zero
        for index, bit in enumerate(word):
            contribution = (multiplier << index) % self.prime
            partial = tuple(bit if contribution >> position & 1 else self.logic.false
                            for position in range(self.width))
            total = self.add(total, partial)
        return total

    def multiply(self, left, right):
        if self.zero in (left, right):
            return self.zero
        total = self.zero
        for index, bit in enumerate(right):
            if bit != self.logic.false:
                total = self.select(bit, self.add(total, left), total)
            if index + 1 < len(right):
                left = self.add(left, left)
        return total


def _transform(words, root, field):
    if len(words) == 1:
        return words
    squared = root * root % field.prime
    even = _transform(words[::2], squared, field)
    odd = _transform(words[1::2], squared, field)
    lower, upper = [], []
    power = 1
    for a, b in zip(even, odd, strict=True):
        twiddled = field.scale(b, power)
        lower.append(field.add(a, twiddled))
        upper.append(field.subtract(a, twiddled))
        power = power * root % field.prime
    return tuple(lower + upper)


def emit_ntt_coefficients(circuit, left, right):
    """Return the uncarried coefficients of the product of two bit polynomials."""
    left, right = tuple(left), tuple(right)
    validate(circuit, left + right)
    if not left or not right:
        return ()
    count = len(left) + len(right) - 1
    length = 1 << (count - 1).bit_length()
    if length > MAX_NTT_LENGTH:
        raise ValueError(f"NTT transform exceeds the {MAX_NTT_LENGTH}-point limit")
    bound = min(len(left), len(right))
    prime, generator = next((p, root) for p, root in _FIELDS if p > bound and (p - 1) % length == 0)
    field = _Field(Logic(circuit), prime)
    root = pow(generator, (prime - 1) // length, prime)

    def spectrum(bits):
        words = tuple((bit, *field.zero[1:]) for bit in bits)
        return _transform(words + (field.zero,) * (length - len(bits)), root, field)

    products = tuple(field.multiply(a, b) for a, b in zip(spectrum(left), spectrum(right), strict=True))
    inverse = _transform(products, pow(root, -1, prime), field)
    scale = pow(length, -1, prime)
    return tuple(field.scale(word, scale)[:bound.bit_length()] for word in inverse[:count])


def emit_ntt_product(circuit, left, right):
    """Carry the exact coefficients in base two to form the unsigned product."""
    left, right = tuple(left), tuple(right)
    if circuit.false is None:
        raise ValueError("NTT product requires a false constant")
    raw = emit_ntt_coefficients(circuit, left, right)
    if not raw:
        return (circuit.false,) * (len(left) + len(right))
    zero = circuit.false
    carry = (zero,) * len(raw[0])
    output = []
    for coefficient in raw:
        total = circuit.add_words_modular((*coefficient, zero), (*carry, zero))
        output.append(total[0])
        carry = total[1:]
    return (*output, carry[0])
