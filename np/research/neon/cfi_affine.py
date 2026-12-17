"""A small parity certificate over the verified four-choice Hall residual."""
import hashlib
from itertools import combinations
import json
from pathlib import Path


def relations(d):
    cells,ex = d["cells"],d["excludes"]
    n = d["order"]
    if len(cells)!=4*n or any(i//4!=row[0] for i,row in enumerate(cells)):
        raise ValueError("need four choices per row, in row order")
    for i,j in combinations(range(n),2):
        values = [x+4*y for x in range(4) for y in range(4)
                  if not (ex[4*i+x]>>(4*j+y)&1)]
        if not values:
            raise ValueError("empty pair relation")
        for mask in range(1,16):
            rhs = {(v & mask).bit_count()%2 for v in values}
            if len(rhs)==1:
                yield i,j,mask,rhs.pop()


def encode(row,n):
    i,j,mask,rhs = row
    return ((mask&3)<<(2*i)) | ((mask>>2)<<(2*j)) | (rhs<<(2*n))


def contradiction(d):
    n = d["order"]
    originals = []
    basis = {}
    for equation in relations(d):
        derivation = 1<<len(originals)
        originals.append(equation)
        value = encode(equation,n)
        while value & ((1<<(2*n))-1):
            pivot = (value & -value).bit_length()-1
            if pivot not in basis:
                basis[pivot] = value,derivation
                break
            value ^= basis[pivot][0]
            derivation ^= basis[pivot][1]
        else:
            if value:
                return [eq for i,eq in enumerate(originals) if derivation>>i&1]
    return []


def verify(d,certificate):
    # Check every permitted cell pair against each stated equation, then
    # cancel coefficients by flipping a separate bit per row coordinate.
    n = d["order"]
    if len(d["cells"])!=4*n or any(row[0]!=i//4 for i,row in enumerate(d["cells"])):
        return False
    odd = 0
    coeff = [0]*(2*n)
    for i,j,mask,rhs in certificate:
        if not (0<=i<j<n and 1<=mask<16 and rhs in (0,1)):
            return False
        for x in range(4):
            for y in range(4):
                if (d["excludes"][4*i+x]>>(4*j+y))&1:
                    continue
                if (((x & mask).bit_count()+(y & (mask>>2)).bit_count())&1)!=rhs:
                    return False
        for p,index in enumerate((2*i,2*i+1,2*j,2*j+1)):
            coeff[index] ^= (mask>>p)&1
        odd ^= rhs
    return not any(coeff) and odd==1


if __name__=="__main__":
    raw = Path(__file__).with_name("cfi_residual.json").read_bytes()
    d = json.loads(raw)
    proof = contradiction(d)
    if not verify(d,proof):
        raise ValueError("no verified contradiction")
    print(json.dumps(dict(residual_sha256=hashlib.sha256(raw).hexdigest(),
                          implied_equations=sum(1 for _ in relations(d)),core=proof),indent=2))
