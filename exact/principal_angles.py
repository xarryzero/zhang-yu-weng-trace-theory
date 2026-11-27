"""Verify the four exact principal-angle coefficient columns for every cyclic word."""
from gzip import open as gzip_open
import json
from pathlib import Path

def product(f,g):
    z=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            z[i+j]+=a*b
    return z

def power(f,n):
    out=[1]
    for _ in range(n):
        out=product(out,f)
    return out

if __name__=='__main__':
    with gzip_open(Path(__file__).with_name('reflection-words.json.gz'),'rt',encoding='utf-8') as src:
        data=json.load(src)
    ex=data['exponents']
    cols=[ex.index([0,5,0]),ex.index([0,0,5])]
    # u=t²-2, D=(u+4)², L=N/D. Flag order: rank 2, rank 1.
    nums=[[[0,0,1],[8,4,1]], [[8,4,1],[4,4,1]]]
    den=[16,8,1]
    tests=0
    for k,gaps in enumerate(data['words']):
        r=sum(x!=0 for x in gaps)
        for i,ci in enumerate(cols):
            for j,cj in enumerate(cols):
                n=nums[i][j]
                target=[x-y for x,y in zip(product(power(n,r),power(den,5-r)),power(n,5))]
                actual=[e[k][ci][cj] for e in data['blocks']]
                assert target==actual,(gaps,i,j,target,actual)
                tests+=1
    print(f'Exact identity in u verified for {tests} word/flag pairs, with integer arithmetic.')
