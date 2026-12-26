"""Verify the displayed factor identities and irreducibility over GF(2).
Polynomials are encoded by binary coefficient bitmasks.
"""
def poly(*exponents):
    return sum(1 << e for e in exponents)
def mul(a, b):
    ans = 0
    while b:
        if b & 1:
            ans ^= a
        a <<= 1
        b >>= 1
    return ans
def rem(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a
def gcd(a, b):
    while b:
        a,b = b,rem(a,b)
    return a
def irreducible(f):
    e=f.bit_length()-1
    z=2
    for k in range(1,e+1):
        z=rem(mul(z,z),f)
        if e % k == 0 and k < e and gcd(f,z^2) != 1:
            return False
    return z == 2
tests = {
    21: [poly(7,5,3,1,0), poly(14,12,7,6,4,3,0)],
    73: [poly(3,1,0), poly(7,6,5,4,2,1,0),
         poly(21,17,15,13,12,8,7,6,5,3,0),
         poly(21,18,17,16,15,11,10,8,3,2,0),
         poly(21,20,19,18,16,10,8,7,4,3,2,1,0)]
}
for n,factors in tests.items():
    product=1
    for f in factors:
        assert irreducible(f)
        product=mul(product,f)
    assert len(set(factors)) == len(factors)
    assert product == poly(n,1,0)
    print(f"T^{n}+T+1: irreducible degrees {[f.bit_length()-1 for f in factors]}")
print("Explicit factor checks passed.")
