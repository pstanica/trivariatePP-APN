"""Exact enumeration for T^7+aT+1 over GF(2^5) and GF(2^11).

Field elements are integers encoding polynomial-basis coefficients.
Rather than testing each (a,x) pair, iterate over nonzero roots x:
a=x^6+x^{-1}. This counts each parameter with the exact multiplicity
of its distinct roots. Also checks the Frobenius orbits at r=5.
"""
from collections import Counter

def mul(a, b, r, modulus):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & (1 << r):
            a ^= modulus
        b >>= 1
    return out

def power(x, n, r, modulus):
    out = 1
    while n:
        if n & 1:
            out = mul(out, x, r, modulus)
        x = mul(x, x, r, modulus)
        n >>= 1
    return out

def enumerate_parameters(r, modulus):
    Q = 1 << r
    # An irreducible modulus gives a field: every nonzero element
    # has a multiplicative inverse. Check that property directly.
    counts = [0] * Q
    for x in range(1, Q):
        inv = power(x, Q-2, r, modulus)
        assert mul(x, inv, r, modulus) == 1
        a = power(x, 6, r, modulus) ^ inv
        counts[a] += 1
    hist = Counter(counts)
    good = [a for a in range(1, Q) if counts[a] == 0]
    assert set(hist) <= {0, 1, 3, 7}
    assert counts[0] == 1
    assert sum(j*n for j,n in hist.items()) == Q-1
    assert 6*hist[3]+42*hist[7] == Q-2
    assert 3*len(good) == Q+1-24*hist[7]
    print(f"r={r}: n_j={dict(sorted(hist.items()))}, |A(r)|={len(good)}")
    return good, hist

if __name__ == "__main__":
    # x^5+x^2+1 and x^11+x^2+1.
    good5, hist5 = enumerate_parameters(5, (1<<5) | (1<<2) | 1)
    assert good5 == [1,8,9,10,11,14,15,18,19,30,31]
    assert hist5[7] == 0
    print("A(5) =", good5)
    left = set(good5)
    orbits = []
    while left:
        x = min(left)
        orbit = []
        while x not in orbit:
            orbit.append(x)
            x = mul(x, x, 5, 37)
        assert set(orbit) <= left
        left.difference_update(orbit)
        orbits.append(orbit)
    assert orbits == [[1], [8,10,14,30,19], [9,11,15,31,18]]
    print("Frobenius orbits:", orbits)
    good11, hist11 = enumerate_parameters(11, (1<<11) | (1<<2) | 1)
    assert len(good11) == 595 and hist11[7] == 11
    print("Binary parameter checks passed.")
