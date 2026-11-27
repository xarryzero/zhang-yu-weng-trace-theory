"""Separate the 26 cyclic word defects for the Householder family."""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction as F
from spectral_chambers import paths,nexts,jwords,jcount,np,exps
from laplacian_chambers import monomial,ix
from reflection_certificate import lagrange
alpha=sorted({min(tuple(w[i:]+w[:i]) for i in range(5)) for a in product(range(6),repeat=5) if sum(a)==5 for w in [a]})
@lru_cache(None)
def expansion(count):
    return monomial(3,[tuple(range(i+1)) for i in count])
def coeff_words():
    K=np.zeros((len(alpha),21,len(paths)),dtype=object)
    for z,c in enumerate(alpha):
        for p,path in enumerate(paths):
            e1=expansion(tuple(sorted(i for i,k in zip(path,c) for _ in range(k))))
            e0=expansion(tuple(sorted(path)))
            for e in exps: K[z,ix[e],p]=e1.get(e,0)-e0.get(e,0)
    return K
def path_g(t):
    v=np.array([t,1,1],dtype=object);n=int(v@v);Q=n*np.eye(3,dtype=object)-2*np.outer(v,v)
    P=np.array([n*n*np.eye(3,dtype=object),Q[:,1:]@Q[:,1:].T,Q[:,2:]@Q[:,2:].T],dtype=object)
    W=np.ones((243,243),dtype=object)
    for i in range(5):W*=P[jwords[None,:,i],paths[:,None,i],nexts[:,None,i]]
    G=np.zeros((243,21),dtype=object)
    np.add.at(G,(np.arange(243)[:,None],jcount[None,:]),W)
    return G
if __name__=='__main__':
    Ks=coeff_words()
    vv=[path_g(i) for i in range(11)]
    ws=lagrange([i*i-2 for i in range(11)])
    coeffrows=[]
    for w in ws:
        gg=sum(k*v for k,v in zip(w,vv))
        assert all(j.denominator==1 for j in gg.flat)
        G=np.array([int(j) for j in gg.flat],dtype=object).reshape(243,21)
        coeffrows.append(Ks@G)
    coeffs=np.array(coeffrows)
    from pathlib import Path
    from gzip import GzipFile
    import json
    assert len(alpha)==26 and len(exps)==21 and coeffs.shape==(11,26,21,21)
    assert (coeffs>=0).all()
    assert sum((coeffs[:,z] == 0).all() for z in range(26))==1
    assert (coeffs[:,alpha.index((1,1,1,1,1))]==0).all()
    # Interpolate even polynomials of degree <=20 in t (degree <=10 in u=t²-2).
    # Q(-t)=S Q(t) S with S=diag(-1,1,1); cyclic closed paths are unchanged.
    for t in (-3,11):
        assert (sum(a*(t*t-2)**j for j,a in enumerate(coeffs))==Ks@path_g(t)).all()
    out=dict(normalization='(t²+2)^10 times (Tr W - Tr (AB)^5)',
        coordinates='u=t²-2; a_i,b_i use successive sorted eigenvalue gaps starting at zero',
        words=alpha,exponents=exps,blocks=coeffs.tolist())
    dst=Path(__file__).resolve().parent/'reflection-words.json.gz'
    payload=json.dumps(out,ensure_ascii=False,separators=(',',':')).encode('utf-8')
    with dst.open('wb') as raw:
        with GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as f:
            f.write(payload)
    print('26 necklaces, coefficients checked',coeffs.size,'positive',(coeffs>0).sum())
    for z,a in enumerate(alpha):
        x=coeffs[:,z]
        print(a, x.min(),(x<0).sum(),(x>0).sum())
