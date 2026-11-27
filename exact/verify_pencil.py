"""Exact checks for the cubic-pencil example. Standard Python 3 only."""
from fractions import Fraction
from itertools import combinations
from math import comb
import json

A = ((0, 0, 0), (0, 16, 0), (0, 0, 25))
B0 = ((5, 0, 5), (0, 5, 0), (5, 0, 5))
B1 = ((5, 4, 0), (4, 5, 3), (0, 3, 5))
I = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))

def mul(a, b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)

def tr(a):
    return sum(a[i][i] for i in range(3))

def det3(m):
    return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))

def pencil(B, x,y,z):
    return tuple(tuple(z*I[i][j]-x*A[i][j]-y*B[i][j] for j in range(3)) for i in range(3))

def trace_word(B, choose_a):
    product = I
    for pos in range(10):
        product = mul(product,A if pos in choose_a else B)
    return tr(product)

def endpoints():
    # The determinant polynomials have separate degrees at most three.
    # Four distinct exact values of each variable certify their identity.
    for x in range(4):
        for y in range(4):
            for z in range(4):
                target = (z-16*x-5*y)*((z-5*y)*(z-25*x-5*y)-25*y*y)
                assert det3(pencil(B0,x,y,z)) == target == det3(pencil(B1,x,y,z))
    results = []
    for t, B in enumerate((B0,B1)):
        total = sum(trace_word(B,set(p)) for p in combinations(range(10),5))
        alt = trace_word(B, set(range(0,10,2)))
        u = 10000-3600*t
        assert alt == 205**5 - 5*205**3*u + 5*205*u*u
        results.append(dict(total=total, mean=str(Fraction(total,comb(10,5))), alternating=alt,
                            scaled_gap=total-comb(10,5)*alt))
    assert results[0]["total"] == results[1]["total"]
    assert results[1]["alternating"]-results[0]["alternating"] == 94556250000
    return results

if __name__ == "__main__":
    print(json.dumps(endpoints(), indent=2))
