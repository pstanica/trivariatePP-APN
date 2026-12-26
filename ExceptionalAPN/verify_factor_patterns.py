"""Independent deterministic checks over F_2 of the universal root-count formula."""
from math import gcd
from itertools import product
from collections import Counter

SQUARE_BYTE = [sum(((b >> j) & 1) << (2*j) for j in range(8)) for b in range(256)]
def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a
def pgcd(a,b):
    while b:
        a,b = b,rem(a,b)
    return a
def square(a):
    result=0; shift=0
    while a:
        result |= SQUARE_BYTE[a & 255] << shift
        shift += 16; a >>= 8
    return result
def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def roots(i,t):
    d=gcd(i,t)
    if (t//d)%7==0: return 2**(2*d)+2**d+1
    return 3 if d%3==0 else 0

for i in range(1,8):
    q=2**i; degree=q*q+q+1
    for B,C in [(0,1),(1,0)]:
        P=(1<<degree) ^ (B<<(q+1)) ^ (C<<1) ^ 1
        x=2; counts={}; wanted=set(divisors(7*i))
        for t in range(1,7*i+1):
            x=rem(square(x),P)
            if t in wanted:
                N=pgcd(P,x^2).bit_length()-1
                assert N==roots(i,t),(i,B,C,t,N,roots(i,t))
                n=N-sum(e*k for e,k in counts.items() if t%e==0)
                assert n%t==0
                counts[t]=n//t
        assert sum(e*k for e,k in counts.items())==degree
        assert x==2
        print(f'i={i}, B={B}, C={C}: { {e:k for e,k in counts.items() if k} }')
print('All binary-coefficient tests passed.')

# Check all root-free coefficient triples for several nonbinary base fields.
def check_base(r,i,mod):
    Q=1<<r; q=1<<i; degree=q*q+q+1
    def mul(a,b):
        v=0
        while b:
            if b&1:v^=a
            a<<=1
            if a&Q:a^=mod
            b>>=1
        return v
    table=[[mul(a,b) for b in range(Q)] for a in range(Q)]
    inv=[0]+[next(b for b in range(1,Q) if table[a][b]==1) for a in range(1,Q)]
    def pw(a,n):
        v=1
        while n:
            if n&1:v=table[v][a]
            a=table[a][a];n>>=1
        return v
    def trim(f):
        while f and f[-1]==0:f.pop()
        return f
    def premainder(f,g):
        f=f[:]
        while len(f)>=len(g) and f:
            k=len(f)-len(g);v=table[f[-1]][inv[g[-1]]]
            row=table[v]
            for j,c in enumerate(g):f[k+j]^=row[c]
            trim(f)
        return f
    def gcd_poly(f,g):
        while g:f,g=g,premainder(f,g)
        return f
    total=0
    for a,b,c in product(range(1,Q),range(Q),range(Q)):
        if any(table[a][pw(x,degree)] ^ table[b][pw(x,q+1)] ^ table[c][x] ^ 1 == 0 for x in range(Q)): continue
        total+=1
        P=[0]*(degree+1);P[0]=1;P[1]=c;P[q+1]=b;P[-1]=a
        z=[0,1]
        wanted=set(divisors(7*i))
        for t in range(1,7*i+1):
            for _ in range(r):
                zz=[0]*(2*len(z)-1)
                for j,v in enumerate(z):zz[2*j]=table[v][v]
                z=premainder(trim(zz),P)
            if t in wanted:
                h=z[:]+[0]*max(0,2-len(z));h[1]^=1
                N=len(gcd_poly(P,trim(h)))-1
                assert N==roots(i,t),(r,i,a,b,c,t,N)
        assert z==[0,1]
    print(f'r={r}, i={i}: checked all {total} root-free triples over F_{Q}')
check_base(2,1,0b111)
check_base(2,3,0b111)
check_base(3,1,0b1011)
check_base(3,2,0b1011)
print('All nonbinary-base tests passed.')
