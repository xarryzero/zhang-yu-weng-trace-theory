"""Independent enumeration check of the fixed-B diameter bound and its equality ray."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import json

I = tuple(tuple(int(r == c) for c in range(3)) for r in range(3))
Q = ((7,-6,6),(6,9,2),(-6,2,9))
B = tuple(tuple(sum((j+1)*Q[r][j]*Q[c][j] for j in range(3)) for c in range(3)) for r in range(3))
C = 154793151881640

def multiply(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*b)) for row in a)

def trace(m):
    return sum(m[i][i] for i in range(3))

def word_value(a,positions):
    p = I
    for j in range(10): p = multiply(p,a if j in positions else B)
    return trace(p)

def case(s,x,y):
    d = (s,s+x,s+x+y)
    a = tuple(tuple(d[r]*I[r][c] for c in range(3)) for r in range(3))
    total = sum(word_value(a,u) for u in combinations(range(10),5))
    alternating = word_value(a,set(range(0,10,2)))
    gap = total - comb(10,5)*alternating
    residual = gap-C*(x+y)**5
    assert residual>=0
    if (x==0 and y==0) or (s==0 and y==0): assert residual==0
    else: assert residual>0
    return dict(s=str(s),x=str(x),y=str(y),scaled_gap=str(gap),residual=str(residual))

print(json.dumps(dict(matrix=B,normalized_constant=str(F(C,comb(10,5)*121**5)),
    cases=[case(*v) for v in [(0,1,0),(0,7,0),(3,0,0),(1,1,1),(0,0,1),(F(1,2),F(2,3),F(4,5))]]),indent=2))
