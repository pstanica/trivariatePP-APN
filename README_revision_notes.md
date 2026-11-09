# Revision notes (November 2026)

All filenames from the supplied GitHub archive are retained unchanged.

- `exceptional_apn_computations.py`: **corrected**. The former statement that 11 good parameters yield 11 pairwise CCZ-inequivalent functions is false. The restricted diagonal power-map calculation is retained with its correct scope. Exact full-matrix identities over F_32 now show `G_8(Lx)=P G_1(x)` and `H_9(Lx)=P G_1(x)` with invertible `L,P`.
- `GaHa_vs_G1H1.ipynb`: **retained as a restricted monomial search**, not a complete EL/CCZ inequivalence test. Incorrect extrapolations corrected.
- `TrivariateCCZ_Ga_LK.ipynb`: **retained as an experimental small-field CCZ/code test**. Its unrestricted CCZ conclusions depend on actual code-isomorphism verification, not on a monomial criterion.
- `TrivariateCCZ_Ga_equiv.ipynb`, `TrivariateCCZ_Ha_equiv.ipynb`: **retained** for diagonal equivalence witnesses only.
- Remaining notebooks and Magma/Python scripts are kept unchanged. They address parameter searches, polynomial identities or differential properties and need not be removed solely due to this classification revision.

The notebook outputs have not all been recomputed. Run them in a matching SageMath/Magma environment before using printed data as a certification. The new F_32 witness verification is Python-only (no extra dependencies) but is run from the main script, which imports `galois`.

**Mathematical caution:** The complete CCZ classification claimed in manuscript v16 still requires proof review. The Göloğlu–Kölsch triprojective construction (arXiv:2605.17545) is a larger family, and does not by itself determine the CCZ classes within these two special subfamilies.
