# Revision notes (December 2026)
 

- `exceptional_apn_computations.py`: **corrected**. The former statement that 11 good parameters yield 11 pairwise CCZ-inequivalent functions is false. The restricted diagonal power-map calculation is retained with its correct scope. Exact full-matrix identities over F_32 now show `G_8(Lx)=P G_1(x)` and `H_9(Lx)=P G_1(x)` with invertible `L,P`.
- `GaHa_vs_G1H1.ipynb`: **retained as a restricted monomial search**, not a complete EL/CCZ inequivalence test. Incorrect extrapolations corrected.
- `TrivariateCCZ_Ga_LK.ipynb`: **retained as an experimental small-field CCZ/code test**. Its unrestricted CCZ conclusions depend on actual code-isomorphism verification, not on a monomial criterion.
- `TrivariateCCZ_Ga_equiv.ipynb`, `TrivariateCCZ_Ha_equiv.ipynb`: **retained** for diagonal equivalence witnesses only.
- Remaining notebooks and Magma/Python scripts are kept unchanged. They address parameter searches, polynomial identities or differential properties and need not be removed solely due to this classification revision.

 Run these in a matching SageMath/Magma environment before using printed data as a certification. The new F_32 witness verification is Python-only (no extra dependencies) but is run from the main script, which imports `galois`.
 
