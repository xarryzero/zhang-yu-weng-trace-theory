"""Exact unisolvent replay of each cyclic word against the physical matrices."""
import gzip
import json
from pathlib import Path
import numpy as np

if __name__=='__main__':
    data=json.loads(gzip.decompress(Path(__file__).with_name('reflection-words.json.gz').read_bytes()))
    blocks=np.array(data['blocks'],dtype=object)
    exps=data['exponents']; words=data['words']
    assert blocks.shape==(11,26,21,21)
    assert all(isinstance(x,int) and x>=0 for x in blocks.flat)
    nodes=[(i,j) for i in range(6) for j in range(6-i)]
    S=np.array([[i**a*j**b for _,a,b in exps] for i,j in nodes],dtype=object)
    ds=[np.diag(np.array([1,1+i,1+i+j],dtype=object)) for i,j in nodes]
    aa=[[np.linalg.matrix_power(d,int(k)) for k in range(6)] for d in ds]
    alti=words.index([1]*5)
    assert np.all(blocks[:,alti]==0)
    interior=[k for k,p in enumerate(exps) if p[0]==0]
    for wi in range(len(words)):
        if wi!=alti:
            assert (blocks[0,wi][np.ix_(interior,interior)]>0).any()
    for t in range(11):
        v=np.array([t,1,1],dtype=object)
        Q=(t*t+2)*np.eye(3,dtype=object)-2*np.outer(v,v)
        bs=[Q@d@Q.T for d in ds]
        C=sum(M*(t*t-2)**k for k,M in enumerate(blocks))
        pred=S@C@S.T
        for i,P in enumerate(aa):
            for j,B in enumerate(bs):
                powers=[p@B for p in P]
                alt=np.linalg.matrix_power(powers[1],5).trace()
                for wi,(e,f,g,h,k) in enumerate(words):
                    direct=(powers[e]@powers[f]@powers[g]@powers[h]@powers[k]).trace()
                    assert direct-alt==pred[wi,i,j]
    print('126,126 direct trace identities verified over integers on a unisolvent grid.')
    print('26 cyclic classes; exactly the alternating class has the zero coefficient table.')
