"""Reproduce the ortho-derivative spectra of G_1 and G_9 over GF(32).

Requires NumPy. Field elements use polynomial-basis integer encodings
modulo x^5+x^2+1. The three input/output coordinates are packed into
15-bit integers, least-significant block first. The Gaussian elimination
below finds the unique nonzero binary vector orthogonal to the image
of each polar map. Cubic homogeneity lets us compute the spectrum using
one normalized representative per GF(32)-line (weight 31).
"""
import numpy as np
from collections import Counter
N=1<<15
def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a&32:a^=37
    return c
M=np.array([[mul(a,b) for b in range(32)] for a in range(32)],dtype=np.int32)
s=np.arange(N,dtype=np.int32)
x,y,z=s&31,(s>>5)&31,s>>10
x2,y2,z2=M[x,x],M[y,y],M[z,z]
reps=np.concatenate([1+(np.arange(1024,dtype=np.int32)<<5),32+(np.arange(32,dtype=np.int32)<<10),[1024]]).astype(np.int32)
for a in (1,9):
    f=(M[x,x2]^M[a,M[x2,z]]^M[y,z2]) | ((M[x2,z]^M[y,y2])<<5) | ((M[x,y2]^M[a,M[y2,z]]^M[z,z2])<<10)
    basis=1<<np.arange(15)
    rows=(f[s[:,None]^basis]^f[s,None]^f[basis]).tolist()
    pi=np.zeros(N,dtype=np.int32)
    for v in range(1,N):
        R=rows[v]; pivot=[]
        for j in range(15):
            idx=next((h for h in range(len(pivot),15) if R[h]>>j&1),None)
            if idx is None: continue
            p=len(pivot); R[p],R[idx]=R[idx],R[p]
            for h in range(15):
                if h!=p and R[h]>>j&1: R[h]^=R[p]
            pivot.append(j)
        assert len(pivot)==14
        k=next(j for j in range(15) if j not in pivot)
        pi[v]=(1<<k)|sum(1<<j for h,j in enumerate(pivot) if R[h]>>k&1)
    spec=Counter()
    for v in reps:
        cnt=np.bincount(pi^pi[s^v],minlength=N)
        c=np.bincount(cnt)
        for k,n in enumerate(c):
            if n:spec[k]+=31*int(n)
    assert sum(spec.values()) == (N-1)*N
    assert sum(k*n for k,n in spec.items()) == (N-1)*N
    expected = {
        1: [651223944, 325713745, 81339195, 13470275, 1778532, 162750, 20615, 0],
        9: [651430745, 325262385, 81497605, 13657980, 1697157, 146909, 14105, 2170],
    }[a]
    assert dict(spec) == {2*j: n for j,n in enumerate(expected) if n}
    assert max(spec) == {1:12,9:14}[a]
    print(a,sorted(spec.items()),sum(spec.values()),flush=True)
