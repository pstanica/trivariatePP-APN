# SageMath
R.<T> = PolynomialRing(GF(2))

# q = 4: Q_{1,4}=T^21+T+1
Q14 = T^21 + T + 1
print(Q14.factor())
print([f.degree() for f, e in Q14.factor() for _ in range(e)])

# q = 8: Q_{1,8}=T^73+T+1
Q18 = T^73 + T + 1
print(Q18.factor())
print([f.degree() for f, e in Q18.factor() for _ in range(e)])
for P in [Q14, Q18]:
    for f, mult in P.factor():
        e = f.degree()
        z = T % f
        for j in range(e):
            z = z^2 % f
        assert z == T % f and mult == 1
        for p in prime_divisors(e):
            z = T % f
            for j in range(e//p):
                z = z^2 % f
            assert gcd(f, z+T) == 1

# q = 2, r = 5: good parameters for T^7+aT+1 over F_{2^5}
F.<u> = GF(2^5, modulus=T^5+T^2+1)
S.<X> = PolynomialRing(F)
good = []
for a in F:
    if a != 0 and not (X^7 + a*X + 1).roots():
        good.append(a)
print([sum(ZZ(b)*2^j for j,b in enumerate(a.vector()))
       for a in good])
print(len(good))
print([(X^7 + a*X + 1).factor() for a in good])
