#!/usr/bin/env python3
"""Pure Python checks for compatible triprojective representatives.
Integers encode binary polynomial coefficients, least significant bit first.
The matrix witnesses verify fixed polynomial identities (not just APN tests).
"""
from math import gcd
from functools import reduce
from operator import xor

def check(r, modulus, i, triples):
    n = 1 << r
    def mul(a,b):
        c=0
        while b:
            if b&1: c ^= a
            b >>= 1
            a <<= 1
            if a&n: a ^= modulus
        return c
    def power(a,k):
        z=1
        while k:
            if k&1: z=mul(z,a)
            a=mul(a,a); k >>= 1
        return z
    def inv(a):
        assert a
        return power(a,n-2)
    q=1<<i
    def matmul(A,B):
        return [[reduce(xor,(mul(A[j][k],B[k][l]) for k in range(3)),0)
                 for l in range(3)] for j in range(3)]
    def frob(A):
        return [[power(x,q) for x in row] for row in A]
    def matrix(a,b,c):
        return [[0,1,0],[power(b,q),0,1],[a^mul(c,power(b,q)),0,c]]
    def determinant(A):
        return reduce(xor,(mul(mul(A[0][j],A[1][k]),A[2][l])
                       for j,k,l in [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]),0)
    def norm(A):
        B=[[1,0,0],[0,1,0],[0,0,1]]
        for _ in range(r):
            B=matmul(B,A); A=frob(A)
        return B
    def cubic(B):
        trace=B[0][0]^B[1][1]^B[2][2]
        s=reduce(xor,(mul(B[j][j],B[k][k])^mul(B[j][k],B[k][j])
                       for j,k in [(0,1),(0,2),(1,2)]),0)
        return (1,trace,s,determinant(B))
    def rootfree(a,b,c):
        return not any(mul(a,power(x,q*q+q+1))^mul(b,power(x,q+1))^mul(c,x)^1==0 for x in range(n))
    def encode(A):
        return sum(A[j][k] << (r*(3*j+k)) for j in range(3) for k in range(3))
    def decode(x):
        return [[(x>>(r*(3*j+k)))&(n-1) for k in range(3)] for j in range(3)]
    def witness(A,C):
        # Solve C R^[q] = R A as a homogeneous binary linear system.
        pivots={}
        for k in range(9*r):
            R=decode(1<<k)
            v=encode(matmul(C,frob(R)))^encode(matmul(R,A))
            u=1<<k
            while v:
                p=v.bit_length()-1
                if p not in pivots:
                    pivots[p]=(v,u); break
                w,z=pivots[p]; v^=w; u^=z
            if not v:
                R=decode(u)
                assert determinant(R) and matmul(C,frob(R))==matmul(R,A)
                return R
        raise AssertionError("no fixed intertwiner")
    assert gcd(r,i)==1
    d=next(d for d in range(1,n) if rootfree(1,0,d))
    reps={cubic(norm(matrix(*p))):p for p in [(1,0,d),(1,d,0)]}
    assert set(reps)=={(1,0,1,1),(1,1,0,1)}
    print(f"r={r}, i={i}, modulus={modulus:#x}, good d={d}")
    for chi,p in reps.items():
        assert rootfree(*p)
        print(" representative",p,"cubic coefficients",chi)
    for p in triples:
        assert rootfree(*p)
        A=matrix(*p); chi=cubic(norm(A)); C=matrix(*reps[chi])
        R=witness(A,C)
        print(" triple",p,"norm",norm(A),"cubic",chi,"target",reps[chi],"R",R)
    # Exhaustively verify root-free iff binary irreducible norm, for small fields.
    if r<=3:
        count=0
        for a in range(1,n):
            for b in range(n):
                for c in range(n):
                    chi=cubic(norm(matrix(a,b,c)))
                    good=rootfree(a,b,c)
                    assert good == (chi in reps)
                    if good:
                        witness(matrix(a,b,c),matrix(*reps[chi])); count+=1
        print(" verified",count,"root-free triples and fixed equivalences")

if __name__=="__main__":
    check(3,0b1011,1,[])
    check(3,0b1011,7,[])
    check(7,0b10000011,1,[(2,1,1),(2,3,15)])
