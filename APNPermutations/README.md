# Infinite families of APN permutations in constrained trivariate classes

D. Bartoli, P. Stănică, *Infinite families of APN permutations in constrained trivariate classes over F₂ᵐ*, [arXiv:2603.15146](https://arxiv.org/abs/2603.15146).
 

| File | Purpose |
| --- | --- |
| `TrivariateMajorPP&APN.ipynb` | Numerical permutation, differential-uniformity, APN and auxiliary-polynomial checks for the two generalized Li–Kaleyski families. |
| `aExistenceThm.ipynb` | Enumerates root-free parameters for various field degrees and companion exponents. |
| `TrivariateCCZ_Ga_equiv.ipynb` | Nonlinearity, Walsh-spectrum, APN/permutation and restricted diagonal-equivalence tests for G_a. |
| `TrivariateCCZ_Ha_equiv.ipynb` | Corresponding tests for H_a. |
| `GaHa_vs_G1H1.ipynb` | Restricted monomial equivalence searches against the original Li–Kaleyski maps. |
| `TrivariateCCZ_Ga_LK.ipynb` | Experimental small-field code-based CCZ-equivalence comparisons. |
| `H01.m` | Magma verification of the H=0 condition in the Type 3 differential-direction analysis. |
| `MagmaCodesThm2.5&NonMonMaps.txt` | Historical Magma resultant calculations and supplementary SageMath excerpts, including restricted monomial searches. |
| `ccz_orthoderivative_certificate.cpp` | Independent ortho-derivative differential-uniformity calculation for G_1 and H_1 for m=3 and m=5. |

Use a SageMath-enabled Jupyter environment for the notebooks (some computations can take substantial time). Run the Magma script with `magma H01.m`. The text file contains explanatory prose and separate code excerpts; extract the relevant code blocks into the appropriate system rather than execute the whole text file.

To run the C++ computation with a GNU-compatible compiler:

```sh
g++ -O3 -std=c++17 ccz_orthoderivative_certificate.cpp -o certificate
./certificate 3
./certificate 5
```

## Scope of historical equivalence computations

A negative diagonal or monomial search is not a proof of unrestricted CCZ-inequivalence. The code excerpts in `MagmaCodesThm2.5&NonMonMaps.txt` include extrapolations from restricted searches; those statements should not be used as full CCZ certificates. Explicit full-matrix witnesses over GF(32) mentioned in the notebooks are in [exceptional_apn_computations.py](../ExceptionalAPN/exceptional_apn_computations.py).
 
