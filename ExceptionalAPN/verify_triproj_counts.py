#!/usr/bin/env python3
"""Exhaustively check the root-free triple count and the two norm cubics.
Usage: python3 verify_triproj_counts.py [--max-r 6].
GF(2^r) elements are binary polynomial coefficient encodings.
The root test marks every triple admitting a root independently of the norm.
"""
import argparse
from math import gcd

MODULI = {1:0b11, 2:0b111, 3:0b1011, 4:0b10011,
          5:0b100101, 6:0b1000011}

def check(r, i):
    Q = 1 << r
    modulus = MODULI[r]
    def multiply(a,b):
        c=0
        while b:
            if b&1: c ^= a
            b >>= 1
            a <<= 1
            if a&Q: a ^= modulus
        return c
    M = [[multiply(a,b) for b in range(Q)] for a in range(Q)]
    def power(a,k):
        z=1
        while k:
            if k&1: z=M[z][a]
            a=M[a][a]; k >>= 1
        return z
    q = 1 << i
    sigma=[power(x,q) for x in range(Q)]
    # P(x)=0 iff c=a*x^(q^2+q)+b*x^q+x^(-1), for x nonzero.
    bad=bytearray(Q**3)
    for x in range(1,Q):
        t=power(x,q*q+q); u=sigma[x]; z=power(x,Q-2)
        for a in range(1,Q):
            base=M[a][t]^z
            for b in range(Q):
                c=base^M[b][u]
                bad[(a*Q+b)*Q+c]=1
    # Multiply current norm matrix on the right by each A^[q^j].
    def norm(a,b,c):
        B=[(1,0,0),(0,1,0),(0,0,1)]
        b=sigma[b]
        d=a^M[c][b]
        for _ in range(r):
            B=[(M[y][b]^M[z][d],x,y^M[z][c]) for x,y,z in B]
            b,d,c=sigma[b],sigma[d],sigma[c]
        return B
    def charpoly(B):
        (a,b,c),(d,e,f),(g,h,j)=B
        tr=a^e^j
        s=M[a][e]^M[b][d]^M[a][j]^M[c][g]^M[e][j]^M[f][h]
        det=M[a][M[e][j]^M[f][h]]^M[b][M[d][j]^M[f][g]]^M[c][M[d][h]^M[e][g]]
        return tr,s,det
    counts={(0,1,1):0,(1,0,1):0}
    primitive=dict.fromkeys(counts,0)
    maximal_proper=[d for d in range(1,r) if r%d==0 and not any(r%e==0 and e%d==0 for e in range(d+1,r))]
    proper=[{x for x in range(Q) if power(x,1<<d)==x} for d in maximal_proper]
    for a in range(1,Q):
        for b in range(Q):
            for c in range(Q):
                key=charpoly(norm(a,b,c))
                rootfree=not bad[(a*Q+b)*Q+c]
                assert rootfree == (key in counts), (r,i,a,b,c,key)
                if rootfree:
                    counts[key]+=1
                    if not any(a in H and b in H and c in H for H in proper):
                        primitive[key]+=1
    want=(Q**3-1)//7
    assert all(x==want for x in counts.values())
    def mobius(n):
        sign=1
        for p in range(2,n+1):
            if n%p==0:
                n//=p; sign=-sign
                if n%p==0: return 0
        return sign
    exact=sum(mobius(s)*(2**(3*(r//s))-1) for s in range(1,r+1) if r%s==0 and s%7!=0)//7
    assert all(x==exact for x in primitive.values()) and exact%r==0
    print(f"r={r}, i={i}, triples={(Q-1)*Q**2}: "
          f"X^3+X+1={counts[(0,1,1)]}, X^3+X^2+1={counts[(1,0,1)]}, "
          f"exact degree per class={exact}, Frobenius orbits={exact//r}",flush=True)
    if r==6:
        # Independently check a concrete group witness for each exponent.
        # The constant-coefficient slice (1,0,1) is root-free at r=6.
        B=norm(1,0,1)
        def matmul(A,C):
            return [tuple(M[A[k][0]][C[0][j]]^M[A[k][1]][C[1][j]]^M[A[k][2]][C[2][j]]
                          for j in range(3)) for k in range(3)]
        I=[(1,0,0),(0,1,0),(0,0,1)]
        A=[(0,1,0),(0,0,1),(1,0,1)]
        zeta=next(x for x in range(2,Q) if power(x,7)==1)
        assert charpoly(B) in counts
        assert matmul(A,[tuple(sigma[x] for x in row) for row in B])==matmul(B,A)
        powers=[I]
        for j in range(1,8): powers.append(matmul(powers[-1],B))
        assert powers[7]==I and powers[1]!=I
        group={tuple(M[power(zeta,j)][x] for row in powers[k] for x in row)
               for j in range(7) for k in range(7)}
        assert len(group)==49
        print(f"  m=6 witness: B={B}, scalar zeta={zeta}, "
              "49 distinct commuting input matrices",flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-r",type=int,choices=range(1,7),default=6)
    args=parser.parse_args()
    for r in range(1,args.max_r+1):
        for i in range(1,max(r,2)):
            if gcd(i,r)==1: check(r,i)
