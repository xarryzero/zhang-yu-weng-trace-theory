"""Independent exact replay. No walk kernel, spectral basis expansion, or
floating point. The triangular interpolation nodes decide a total-degree-5
polynomial in two variables, independently for each spectrum.
"""
import json
from math import comb
from pathlib import Path
import numpy as np

def mixed(A,B):
    row={(0,0):np.eye(3,dtype=object)}
    for i in range(6):
        for j in range(6):
            if i+j:
                m=A@row[i-1,j] if i else 0
                row[i,j]=m+B@row[i,j-1] if j else m
    return row[5,5].trace()-252*np.linalg.matrix_power(A@B,5).trace()

def replay():
    data=json.loads(Path(__file__).with_name('reflection-integers.json').read_text())
    blocks=np.array(data['blocks'],dtype=object)
    assert blocks.shape==(11,21,21)
    assert all(isinstance(x,int) and x>=0 for x in blocks.flat)
    E=data['spectrum_exponents']
    nodes=[(i,j) for i in range(6) for j in range(6-i)]
    S=np.array([[i**a*j**b for _,a,b in E] for i,j in nodes],dtype=object)
    ds=[np.diag(np.array([1,1+i,1+i+j],dtype=object)) for i,j in nodes]
    uidx=E.index([3,1,1])
    for t in range(11):
        v=np.array([t,1,1],dtype=object)
        Q=(t*t+2)*np.eye(3,dtype=object)-2*np.outer(v,v)
        assert np.array_equal(Q@Q,(t*t+2)**2*np.eye(3,dtype=object))
        C=sum(M*(t*t-2)**k for k,M in enumerate(blocks))
        assert C[uidx,uidx]==33600*(t*t-2)*t**4*(t*t+2)**6
        predictions=2*S@C@S.T
        bs=[Q@d@Q.T for d in ds]
        for i,A in enumerate(ds):
            for j,B in enumerate(bs):
                assert predictions[i,j]==mixed(A,B)
    print('4,851 exact identifications on a unisolvent grid; all coefficients nonnegative.')
    print('Nonzero entries:',sum(x>0 for x in blocks.flat))
    print('The (3,1,1; 3,1,1) coefficient has the asserted factorization.')
if __name__=='__main__': replay()
