"""Verify the illustrative arithmetic density table by finite residue count.
These inputs illustrate the formula; not every row is realized by an
auxiliary polynomial of the triprojective family.
"""
from math import lcm,gcd
from fractions import Fraction
rows = [
 (1,(7,),Fraction(6,7),[7]),
 (1,(3,),Fraction(2,3),[3]),
 (1,(5,),Fraction(4,5),[5]),
 (1,(3,5),Fraction(8,15),[3,5,9,15,21,25,27]),
 (1,(3,7),Fraction(4,7),[3,7,9,15,21,27,33,35,39]),
 (1,(5,7),Fraction(24,35),[5,7,15,21,25,35,45,49,55,63,65]),
 (1,(3,5,7),Fraction(16,35),57),
 (1,(7,14),Fraction(6,7),[7]),
 (2,(7,),Fraction(6,7),[7,21]),
 (2,(21,),Fraction(20,21),[21,63]),
 (2,(7,14),Fraction(6,7),[7,21]),
]
for i,E,expected,expected_bad in rows:
    M=lcm(2*i,*E)
    adm=[t for t in range(M) if t%2 and gcd(i,t)==1]
    bad=[t for t in adm if any(t%e == 0 for e in E)]
    delta=Fraction(len(adm)-len(bad),len(adm))
    assert delta == expected
    assert (len(bad) if isinstance(expected_bad,int) else bad) == expected_bad
    crt=all(gcd(a,b)==1 for j,a in enumerate((2*i,*E)) for b in (2*i,*E)[j+1:])
    print(f"i={i}, E={E}, M={M}, admissible={len(adm)}, delta={delta}, CRT={crt}, bad={bad}")
print("Density table checks passed.")
