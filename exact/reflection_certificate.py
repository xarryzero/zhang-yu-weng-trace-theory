"""Exact certificate for ordered spectra in a one-parameter reflection family.
Integer interpolation is at eleven exact points in u=t^2-2. The degree is
at most ten (five factors quadratic in the entries of the numerator of Q).
"""
from fractions import Fraction as F
import json
from pathlib import Path
from spectral_chambers import K, paths, nexts, jwords, pc, jcount, np, exps

def coeff(t):
    v=np.array([t,1,1],dtype=object)
    n=int(v@v)
    Q=n*np.eye(3,dtype=object)-2*np.outer(v,v)
    P=np.array([n*n*np.eye(3,dtype=object),Q[:,1:]@Q[:,1:].T,Q[:,2:]@Q[:,2:].T],dtype=object)
    W=np.ones((243,243),dtype=object)
    for i in range(5):
        W*=P[jwords[None,:,i],paths[:,None,i],nexts[:,None,i]]
    G=np.zeros((21,21),dtype=object)
    np.add.at(G,(pc[:,None],jcount[None,:]),W)
    return K.astype(object).T@G

def lagrange(nodes):
    cols=[]
    for j,v in enumerate(nodes):
        p=[F(1)]
        for i,s in enumerate(nodes):
            if i!=j:
                p=[(a-s*b)/(v-s) for a,b in zip([F(0)]+p,p+[F(0)])]
        cols.append(p)
    return list(zip(*cols))

def certificate():
    vals=[coeff(i) for i in range(11)]
    weights=lagrange([i*i-2 for i in range(11)])
    blocks=[]
    for row in weights:
        a=sum(val*w for val,w in zip(vals,row))
        assert all(x.denominator==1 for x in a.flat)
        blocks.append(np.array([int(x) for x in a.flat],dtype=object).reshape(21,21))
    for t in (11,-3):
        assert (sum((t*t-2)**j*a for j,a in enumerate(blocks))==coeff(t)).all()
    return blocks

if __name__=='__main__':
    blocks=certificate()
    print([(min(a.flat),sum(x>0 for x in a.flat),sum(x<0 for x in a.flat)) for a in blocks])
    for k in range(11):
        if min(blocks[k].flat)<0:
            print('first negative',k,np.argwhere(blocks[k]<0)[0]);break
    out={'spectrum_exponents':exps, 'orientation_parameter':'u=t^2-2',
         'normalization':'126*(t^2+2)^10 times the averaged gap',
         'blocks':[a.tolist() for a in blocks]}
    dst=Path(__file__).resolve().parent/'reflection-integers.json'
    dst.write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='utf-8')
