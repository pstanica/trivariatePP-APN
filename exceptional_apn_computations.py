"""
Computational supplement for:
  "Toward exceptional APN behavior in some trivariate families"
  D. Bartoli, P. Stanica

All computations use only Python 3 + the `galois` library.
Install via:  pip install galois

This file verifies:
  1. The 11 good parameters a in F_{2^5} for q=2, i=1 (Table: good a)
  2. Q_{a,q} is irreducible of degree 7 over F_{2^r} for every good a
     (Theorem: irreducibility for prime d)
  3. Bad extension degrees = multiples of 35, i.e. m ≡ 0 (mod 35)
  4. Explicit density δ = 6/7 (Corollary: density formula)
  5. Restricted diagonal-parameter invariant (NOT a CCZ invariant),
     together with independently verified F_32-linear equivalence witnesses.
     No conclusion of CCZ-inequivalence follows from diagonal non-equivalence.
  6. General density formula δ = |R_good|/|R_adm| via inclusion-exclusion,
     and the CRT product formula δ = ∏(1 - 1/e_j) when gcd(e_j, 2i)=1
"""

import galois
from math import gcd
from fractions import Fraction
from functools import reduce
from itertools import combinations

# ─── Utilities ────────────────────────────────────────────────────────────────

def lcm_list(lst):
    return reduce(lambda a, b: a * b // gcd(a, b), lst, 1)

def density(E, i):
    """
    Compute δ(a,q;r) = |R_good| / |R_adm| exactly as a Fraction.

    Parameters
    ----------
    E : list of int
        Irreducible factor degrees of Q_{a,q} over F_{2^r}.
    i : int
        The exponent, q = 2^i.

    Returns
    -------
    delta  : Fraction   -- the density
    M      : int        -- the modulus lcm(2i, e_1, ..., e_s)
    R_adm  : list       -- admissible residues mod M
    R_good : list       -- good residues mod M
    """
    M = lcm_list([2 * i] + list(E))
    R_adm  = [u for u in range(1, M + 1)
              if u % 2 == 1 and gcd(u, i) == 1]
    R_good = [u for u in R_adm if all(u % e != 0 for e in E)]
    return Fraction(len(R_good), len(R_adm)), M, R_adm, R_good


def crt_density(E, i):
    """
    CRT product formula δ = ∏_j (1 - 1/e_j), valid when gcd(e_j, 2i) = 1 for all j.
    Returns None if the gcd condition fails for any factor.
    """
    if any(gcd(e, 2 * i) != 1 for e in E):
        return None
    result = Fraction(1)
    for e in E:
        result *= Fraction(e - 1, e)
    return result


# ─── Section 1: Good parameters for q=2, r=5 ─────────────────────────────────

def find_good_parameters(q, r):
    """
    Find all a in F_{2^r}^* such that Q_{a,q}(T) = T^d + aT + 1
    has no root in F_{2^r}, where d = q^2 + q + 1.
    """
    i   = q.bit_length() - 1   # q = 2^i
    d   = q * q + q + 1
    F   = galois.GF(2 ** r)
    good, bad = [], []
    for a in F.elements:
        if a == F(0):
            continue
        coeffs = [F(1)] + [F(0)] * (d - 2) + [a, F(1)]
        poly   = galois.Poly(coeffs, field=F)
        roots  = poly.roots()
        (good if len(roots) == 0 else bad).append(a)
    return good, bad, d


# ─── Section 2: Factor Q_a and collect E(a,q;r) ──────────────────────────────

def factor_Qa(a_elem, q, r):
    """
    Factor T^d + a*T + 1 over F_{2^r}.
    Returns list of (irreducible_poly, degree, multiplicity).
    """
    d     = q * q + q + 1
    F     = galois.GF(2 ** r)
    a_int = int(a_elem)
    coeffs = [F(1)] + [F(0)] * (d - 2) + [F(a_int), F(1)]
    poly   = galois.Poly(coeffs, field=F)
    irrs, mults = poly.factors()
    return [(p, p.degree, m) for p, m in zip(irrs, mults)]


# ─── Section 3: Verify extension-degree theorem ───────────────────────────────

def bad_extension_degrees(E, r):
    """
    Given E = set of irreducible factor degrees over F_{2^r},
    returns the predicate: Q_a has a root in F_{2^m} iff r*e | m for some e in E.
    Equivalently (writing m = r*t): e | t for some e in E.
    """
    def is_bad(m):
        if m % r != 0:
            return False
        t = m // r
        return any(t % e == 0 for e in E)
    return is_bad


# ─── Section 4: diagonal test and full-matrix witnesses ──────────────────────

def diagonal_parameter_test(good_a_list, q, r):
    """Report ONLY the scalar-power parameter separation.

    This is a restricted diagonal test, not a CCZ classification.  A general
    K-linear input/output change of basis need not be diagonal.  In
    particular, non-diagonal equivalences below identify distinct parameters.
    """
    d = q*q + q + 1
    g = gcd(d, (1 << r)-1)
    return g == 1, len(good_a_list)*(len(good_a_list)-1)//2, g


def verify_F32_linear_witnesses():
    """Exhaustively verify two non-diagonal K-linear equivalences in F_32^3.

    Field encoding uses F_2[t]/(t^5+t^2+1), t represented by integer 2.
    The matrices use columns as input coefficients; see matvec below.
    Both maps are homogeneous quadratic, so checking all 32^3 input tuples
    proves the exact function identities without relying on numerical CCZ
    invariants or an equivalence search.
    """
    mod = 0x25
    def mul(x,y):
        z = 0
        while y:
            if y & 1: z ^= x
            y >>= 1
            x <<= 1
            if x & 32: x ^= mod
        return z
    def pow2(x): return mul(x,x)
    def matvec(M,v):
        return tuple(mul(M[j][0],v[0]) ^ mul(M[j][1],v[1]) ^ mul(M[j][2],v[2]) for j in range(3))
    def G(a,v):
        x,y,z=v; X,Y,Z=pow2(x),pow2(y),pow2(z)
        return (mul(X,x)^mul(a,mul(X,z))^mul(y,Z),
                mul(X,z)^mul(Y,y),
                mul(x,Y)^mul(a,mul(Y,z))^mul(Z,z))
    def H(a,v):
        x,y,z=v; X,Y,Z=pow2(x),pow2(y),pow2(z)
        return (mul(X,x)^mul(a,mul(x,Y))^mul(y,Z),
                mul(x,Y)^mul(Z,z),
                mul(X,z)^mul(Y,y)^mul(a,mul(Y,z)))
    # Matrices L,P satisfy H_9(Lx) = P G_1(x).
    LH=((22,1,10),(7,21,1),(1,21,29))
    PH=((1,22,5),(7,12,13),(17,1,24))
    # Matrices L,P satisfy G_8(Lx) = P G_1(x).
    LG=((30,12,31),(18,19,8),(10,9,2))
    PG=((1,4,16),(25,24,27),(2,6,1))
    cases=[('H_9(Lx)=P G_1(x)',H,9,LH,PH),
           ('G_8(Lx)=P G_1(x)',G,8,LG,PG)]
    for name,F,a,L,P in cases:
        for x in range(32):
            for y in range(32):
                for z in range(32):
                    v=(x,y,z)
                    if F(a,matvec(L,v))!=matvec(P,G(1,v)):
                        raise AssertionError((name,v))
        print('VERIFIED:',name,'for all 32^3 inputs')
    # Check invertibility independently via Gaussian elimination over F_32.
    def rank(M):
        rows=[list(row) for row in M]
        piv=0
        for col in range(3):
            ix=next((r for r in range(piv,3) if rows[r][col]),None)
            if ix is None:continue
            rows[ix],rows[piv]=rows[piv],rows[ix]
            for r in range(3):
                if r!=piv and rows[r][col]:
                    c=rows[r][col];d=rows[piv][col]
                    for k in range(col,3):
                        rows[r][k]^=mul(c,mul(rows[piv][k],inverse(d)))
            piv+=1
        return piv
    def inverse(x):
        if not x:raise ZeroDivisionError()
        z=1
        for _ in range(30): z=mul(z,x)
        return z
    for M in (LH,PH,LG,PG):
        assert rank(M)==3, 'witness matrix not invertible'
    print('VERIFIED: all four witness matrices are invertible over F_32')


# ─── Main Computation ─────────────────────────────────────────────────────────

if __name__ == "__main__":

    # ── Setup ──────────────────────────────────────────────────────────────────
    q = 2;  i = 1;  r = 5

    print("=" * 70)
    print(f"COMPUTATION: q={q} (i={i}),  r={r},  F_{{2^{r}}}")
    print("=" * 70)

    # ── Step 1: Good parameters ────────────────────────────────────────────────
    good_a, bad_a, d = find_good_parameters(q, r)
    print(f"\nd = q^2+q+1 = {d}")
    print(f"Good parameters (Q_a root-free over F_{{2^{r}}}): {len(good_a)} of {2**r - 1}")
    print(f"Bad  parameters: {len(bad_a)}")
    print(f"Good a values (integer repr.): {sorted(int(a) for a in good_a)}")

    # ── Step 2: Factor Q_a for each good a ────────────────────────────────────
    print(f"\n{'a':>8} | {'Factor degrees':30} | {'E(a,q;r)':12} | M")
    print("-" * 65)
    all_E = {}
    for a in good_a:
        factors  = factor_Qa(a, q, r)
        degs     = sorted(deg * mult for _, deg, mult in factors)
        E        = sorted(set(degs))
        M        = lcm_list([2 * i] + E)
        all_E[int(a)] = E
        deg_str  = " · ".join(f"({deg})" + (f"^{mult}" if mult > 1 else "")
                               for _, deg, mult in factors)
        print(f"{int(a):>8} | {deg_str:30} | {str(E):12} | {M}")

    # ── Irreducibility theorem observation ────────────────────────────────────
    all_irreducible = all(E == [d] for E in all_E.values())
    print(f"\nAll good a give irreducible Q_a (degree {d})? {all_irreducible}")
    if all_irreducible:
        print(f"Proof via root-degree argument: if f|Q_a with deg f = k < {d},")
        print(f"then root α lies in F_{{2^{{rk}}}}, so {d}|rk. Since gcd({d},r)=1 for")
        print(f"odd r with {d}∤r, we get {d}|k < {d}: contradiction.")

    # ── Step 3: Extension degrees ──────────────────────────────────────────────
    print(f"\n{'─'*70}")
    print("EXTENSION DEGREES  (using E = {7} universally)")
    print(f"{'─'*70}")
    E   = [d]          # = [7]
    M   = lcm_list([2 * i] + E)   # = lcm(2,7) = 14
    is_bad = bad_extension_degrees(E, r)
    print(f"E = {E},  M = lcm(2·{i}, {d}) = {M}")
    print(f"Bad  m (has root): those with {r*d} | m, i.e. m ∈ "
          f"{[r*d*k for k in range(1, 7)]} ...")
    print(f"Good arithmetic progression (Thm 3.8): m = {r}·(1 + {M}·k)")
    prog = [r * (1 + M * k) for k in range(8)]
    print(f"  = {prog} ...")
    print()
    print(f"{'m':>6} | {'35|m':>6} | {'APN?':>6}")
    print("-" * 25)
    for m in [5, 15, 25, 35, 45, 55, 65, 75, 105, 175]:
        bad = is_bad(m)
        print(f"{m:>6} | {'yes' if m % 35 == 0 else 'no':>6} | {'NO (bad)' if bad else 'YES':>8}")

    # ── Step 4: Density ────────────────────────────────────────────────────────
    print(f"\n{'─'*70}")
    print("DENSITY  δ(a,q;r)")
    print(f"{'─'*70}")
    delta, M, R_adm, R_good = density(E, i)
    delta_crt = crt_density(E, i)
    print(f"E = {E},  M = {M}")
    print(f"|R_adm|  = {len(R_adm)}   {R_adm}")
    print(f"|R_good| = {len(R_good)}   {R_good}")
    print(f"δ = {len(R_good)}/{len(R_adm)} = {delta}")
    if delta_crt is not None:
        match = "✓" if delta_crt == delta else "✗"
        print(f"CRT formula ∏(1-1/e_j) = {delta_crt}  {match}")
    print()
    print("Interpretation: 6/7 ≈ 85.7% of admissible extensions are good.")
    print("The unique bad residue class is t ≡ 7 (mod 14), i.e., 35 | m.")
    print()
    print("Good residue classes mod 14:")
    for u in R_good:
        vals = [r * (u + M * k) for k in range(5)]
        print(f"  t ≡ {u:>2} (mod {M}):  m = {vals[0]}, {vals[1]}, {vals[2]}, ...")

    # ── Step 5: restricted diagonal parameter test / full linear witnesses ──
    print(f"\n{'─'*70}")
    print('DIAGONAL PARAMETER TEST (NOT A CCZ-INEQUIVALENCE TEST)')
    print(f"{'─'*70}")
    bij, n_pairs, g = diagonal_parameter_test(good_a, q, r)
    print(f'gcd(q^2+q+1, 2^{r}-1) = {g}')
    print(f'The power map a -> a^(q^2+q+1) is injective: {bij}')
    print('Distinct power invariants separate parameters only under the')
    print('restricted diagonal transformations for which the formula applies.')
    print('They do NOT imply CCZ-inequivalence or general K-linear inequivalence.')
    if q == 2 and r == 5:
        verify_F32_linear_witnesses()
        print('Hence distinct parameters 1 and 8 are K-linearly/CCZ-equivalent;')
        print('furthermore G_1 and H_9 are K-linearly/CCZ-equivalent.')
        print('No count of full CCZ classes is inferred from this computation.')

    # ── General density table ──────────────────────────────────────────────────
    print(f"\n{'─'*70}")
    print("GENERAL DENSITY TABLE  (various E and i)")
    print(f"{'─'*70}")
    print(f"{'E':20} | {'i':>2} | {'M':>5} | {'δ':>8} | CRT formula")
    print("-" * 65)
    cases = [
        ([7], 1), ([3], 1), ([5], 1), ([3, 5], 1), ([3, 7], 1),
        ([5, 7], 1), ([3, 5, 7], 1), ([7, 14], 1),
        ([7], 2), ([21], 2), ([7, 14], 2),
    ]
    for E_case, i_case in cases:
        dlt, M_case, Ra, Rg = density(E_case, i_case)
        crt = crt_density(E_case, i_case)
        crt_str = (f"∏(1-1/e_j) = {crt} ✓" if crt == dlt
                   else f"∏(1-1/e_j) = {crt} ✗" if crt is not None
                   else "(gcd cond. fails)")
        print(f"{str(E_case):20} | {i_case:>2} | {M_case:>5} | {str(dlt):>8} | {crt_str}")

    print()
    print("Note: CRT formula δ = ∏(1-1/e_j) holds iff gcd(e_j, 2i)=1 for all j.")
    print("When E={7, 14}, gcd(14,2)=2≠1, but the direct count still gives 6/7.")
