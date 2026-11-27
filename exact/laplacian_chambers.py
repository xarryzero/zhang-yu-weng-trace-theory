"""Exact word expansion in chambers of a scaled symmetric Z-matrix, order (5,5)."""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import comb
import numpy as np


def comp(n, k):
    if k == 1:
        yield (n,)
    else:
        for x in range(n + 1):
            for y in comp(n - x, k - 1):
                yield (x,) + y


def monomial(d, terms):
    p = {(0,) * d: 1}
    for row in terms:
        q = Counter()
        for key, coeff in p.items():
            for i in row:
                a = list(key)
                a[i] += 1
                q[tuple(a)] += coeff
        p = q
    return p


def orders(perm):
    return [tuple(range(1 + perm.index(i))) for i in range(3)]


def walkcounts(w):
    return tuple(w.count(i) for i in range(3))


exps = list(comp(5, 3))
edges = list(comp(5, 6))
ei = {m:i for i,m in enumerate(edges)}
ix = {m:i for i,m in enumerate(exps)}
eij = {(0,1):3,(1,2):4,(0,2):5}
rows = {i:(i, *[e for pair,e in eij.items() if i in pair]) for i in range(3)}
K = np.zeros((21,21),dtype=np.int64)
F = np.zeros((21,252),dtype=np.int64)
for a, count in enumerate(exps):
    w = tuple(i for i,n in enumerate(count) for _ in range(n))
    if max(count) == 5:
        continue
    terms = Counter()
    for alpha in comp(5,5):
        seq=[tuple(range(i+1)) for i,j in zip(w,alpha) for _ in range(j)]
        terms.update(monomial(3, seq))
    minus = monomial(3, [tuple(range(i+1)) for i in w])
    for key in exps:
        K[a,ix[key]] = terms[key] - 126*minus.get(key,0)

for w in product(range(3),repeat=5):
    a=ix[walkcounts(w)]
    seq=[]
    sign=1
    for i,j in zip(w, w[1:]+w[:1]):
        if i==j:
            seq.append(rows[i])
        else:
            seq.append((eij[min(i,j),max(i,j)],))
            sign=-sign
    for key, cf in monomial(6,seq).items():
        F[a,ei[key]]+=sign*cf

def chamber(perm):
    S=np.zeros((21,21),dtype=np.int64)
    sr=orders(perm)
    for a,count in enumerate(exps):
        for key,c in monomial(3,[sr[i] for i,n in enumerate(count) for _ in range(n)]).items():
            S[a,ix[key]]=c
    return np.einsum('ia,ib,ic->abc',K,S,F, optimize=True)

if __name__=='__main__':
    for perm in permutations(range(3)):
        c=chamber(perm)
        ng=np.argwhere(c<0)
        print(perm,'min',c.min(),'negative',len(ng),'positive',np.sum(c>0),
              [(exps[i],exps[j],edges[k],int(c[i,j,k])) for i,j,k in ng[:2]])
