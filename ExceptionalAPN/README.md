# Strong multivariate exceptional APN maps

Computational supplement for the article **Strong multivariate exceptional APN maps and positive-density towers in triprojective families**, by Daniele Bartoli and Pantelimon Stănică.

The computations below reproduce the finite-field data used in the manuscript. They are deterministic checks, not substitutes for the mathematical proofs. File names are independent of theorem and example numbering, so the code can be maintained while the manuscript is revised.

## Requirements

- Python 3.9 or later (the scripts were tested with Python 3.12.16).
- NumPy for the ortho-derivative script only (tested with NumPy 2.3.5).
- SageMath is optional, for running the exact listing included in the manuscript. The Python scripts do not require SageMath.

Create an optional virtual environment and install the dependency:

```sh
python3 -m venv .venv
# macOS/Linux
source .venv/bin/activate
python -m pip install -r requirements.txt
```

On Windows PowerShell, activate the environment with `.venv\Scripts\Activate.ps1`.

## Scripts

| Script | Mathematical computation | Expected outcome |
| --- | --- | --- |
| `verify_explicit_factors.py` | Multiplies the explicit binary factors and verifies irreducibility with Frobenius/GCD tests. | For q=4, degrees 7,14; for q=8, degrees 3,7,21,21,21. |
| `verify_binary_parameters.py` | Enumerates the number of roots of T^7+aT+1 by counting the parameters associated with nonzero roots; checks the root-counting identity and the Frobenius orbits. | 11 good parameters for r=5 (n7=0), 595 for r=11 (n7=11); the three orbits for r=5. |
| `verify_density_table.py` | Computes the admissible and excluded residue classes modulo lcm(2i,E), and their relative densities, for every row of the illustrative arithmetic table. | All densities and excluded classes match. The rows illustrate arithmetic inputs, not necessarily realizable factor-degree sets. |
| `verify_factor_patterns.py` | Checks the universal root-count formula independently using modular squaring and polynomial GCDs, and reconstructs the binary factor-degree multisets. | Both binary triples for i=1,...,7; all 18,18,146,146 root-free triples over GF(4) and GF(8) in the specified cases. For i=7 there are 337 factors of degree 49. |
| `verify_ortho_derivative.py` | Constructs the ortho-derivatives of G_1 and G_9 over GF(32) via binary Gaussian elimination and computes their complete differential spectra. | Differential uniformities 12 and 14, respectively, and all counts in the manuscript's spectrum table. |
| `verify_explicit_data.sage` | Optional exact SageMath listing from the appendix, for explicit factorization and the good parameters over GF(32). | The same factor-degree multisets and 11 good parameters. |

The field GF(32) is represented using the modulus (u^5+u^2+1). In the ortho-derivative calculation the first coordinate is packed in the least-significant five bits. The binary parameter script additionally uses the modulus (u^{11}+u^2+1) for GF(2048); the inverse identity is verified for every nonzero field element.

## Reproduce the computations

From this directory, run:

```sh
python verify_explicit_factors.py
python verify_binary_parameters.py
python verify_density_table.py
python verify_factor_patterns.py
python verify_ortho_derivative.py
```

All Python verification scripts assert the relevant identities and return an error if a check fails. The exact console outputs from the tested runs are in `results/`. The ortho-derivative check uses all 1057 normalized GF(32)-line directions, with multiplicity 31, and is the most intensive calculation. No random sampling is used.

For the optional SageMath version:

```sh
sage verify_explicit_data.sage
```

SageMath was not available in the environment used to re-run the Python scripts. The optional listing is reproduced directly from the manuscript; its stated data are independently checked by the Python scripts.

## Manuscript correspondence

- **Arithmetic persistence and density**: the residue table and binary factorization checks.
- **CCZ-equivalence of persistent families**: the good-parameter enumeration, Frobenius orbits, 22 fixed-polynomial towers at r=5, and the differential spectra of the two ortho-derivatives.
- **Persistence in the full triprojective family**: the universal root-count and factor-degree checks.
- **Reproducibility of the finite-field computations**: the explicit factors, optional SageMath listing, and ortho-derivative calculation.

 The scripts do not rely on LaTeX theorem numbers.

## Earlier computational supplement

The original `exceptional_apn_computations.py` is preserved byte for byte from our earlier repository. It covers binary goodness, factorization, density, restricted diagonal invariants and explicit GF(32)-linear-equivalence witnesses. It requires the Python `galois` package in addition to its standard-library imports (`python -m pip install galois`). Some of its internal references use older manuscript numbering. Treat the current mathematical paper and the new tested scripts as the reference for the general density formula and unrestricted CCZ conclusions. In particular, the CRT product formula requires the factor degrees to be pairwise coprime and coprime to 2i.  
