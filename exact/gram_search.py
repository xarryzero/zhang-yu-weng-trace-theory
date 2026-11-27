"""Deterministic exact Gaussian-integer Gram search. Positive denominators
only rescale the homogeneous inequality, so integer Grams suffice here.
Uses real 6x6 blocks for Gaussian integers and unbounded Python integers.
"""
import json
from random import Random
import numpy as np

def gram(rng, rank, is_complex):
    re = np.array([[rng.randint(-3,3) for _ in range(3)] for _ in range(rank)],dtype=object)
    im = np.array([[rng.randint(-3,3) if is_complex else 0 for _ in range(3)] for _ in range(rank)],dtype=object)
    x = re.T@re+im.T@im
    y = re.T@im-im.T@re
    return np.block([[x,-y],[y,x]])

def check(A,B):
    I=np.eye(6,dtype=object)
    table={(0,0): I}
    for a in range(6):
        for b in range(6):
            if a or b:
                v=A@table[a-1,b] if a else 0
                table[a,b]=v+B@table[a,b-1] if b else v
    lhs=int(table[5,5].trace())//2
    rhs=int(np.linalg.matrix_power(A@B,5).trace())//2
    return lhs-252*rhs

def run():
    rng=Random(550327)
    out={}
    for kind in ('real','complex'):
        counts=dict(negative=0,zero=0,positive=0)
        least=None
        for i in range(600):
            A=gram(rng,1+i%3,kind=='complex')
            B=gram(rng,1+(i//3)%3,kind=='complex')
            gap=check(A,B)
            counts['positive' if gap>0 else 'negative' if gap<0 else 'zero']+=1
            if gap>0:
                least=gap if least is None else min(least,gap)
        out[kind]=dict(counts=counts,least_strictly_positive_unnormalized_gap=least)
    return out

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
