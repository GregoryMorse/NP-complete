"""Independent arithmetic for T01 output sizes; no circuit construction."""

from math import comb
from .model import CNFSize


def tsp_statistics(problem,*,width_three=False,degree_encoding="auto"):
    n=problem.nvertices
    if n<3:return {"n":0,"m":1,"L":0,"k":0}
    degree=("counter" if n>=(6 if width_three else 8) else "direct") if degree_encoding=="auto" else degree_encoding
    p=n*(n-1)//2
    h=(n-1)**2 if n>=6 else 0
    s_connect=h*max(n-2,0) if width_three else 0
    if degree=="direct":
        gates=0
        dm=n*((n-1)+comb(n-1,3))
        dl=n*((n-1)*(n-2)+3*comb(n-1,3))
        s_degree=n*(n-1)*max(n-5,0) if width_three else 0
    elif degree=="counter":
        gates=n*(3*n-8) if n>=4 else 0
        dm=n*(10*n-26) if n>=4 else 2*n
        dl=n*(23*n-61) if n>=4 else 2*n
        s_degree=0
    else:raise ValueError("unknown degree encoding")
    width=problem.bit_width+(n-1).bit_length()
    active=problem.budget<n*((1 << problem.bit_width)-1)
    adders=p*width if active else 0
    comparison=width-1 if active else 0
    zeroes=width-problem.budget.bit_count() if active else 0
    split=s_degree+s_connect
    variables=p+1+gates+n*h+3*adders+comparison+split
    clauses=1+dm+h*(4*n-2)+(n-1 if h else 0)+10*adders+3*comparison+zeroes+3*split
    literals=1+dl+h*(10*n-6)+(n-1 if h else 0)+30*adders+7*comparison+2*zeroes+6*split
    raw_width=max(3 if active or gates or n>=4 else 1,n+1 if h else 0,n-2 if degree=="direct" else 0)
    k=min(raw_width,3) if width_three else raw_width
    return {"n":variables,"m":clauses,"L":literals,"k":k}


def tsp_cnf_size(problem,**options):
    stats=tsp_statistics(problem,**options)
    return CNFSize(stats["n"],stats["m"],stats["L"])
