[日本語 README](README.ja.md)

# hilbert21-bolibrukh

**We verified a rank-4 counterexample to the strong form of Hilbert’s 21st problem for Fuchsian systems in Lean 4.37.0.** No complex matrices $P,Q$ realize the 3 prescribed right actions from a common invertible initial value without introducing poles beyond the 3 specified points.

The [final theorem](Hilbert21/Obstruction.lean) directly proves the [Wave 1 statement](Hilbert21/Problem.lean). It can also be used from another Lean file with the following types.

```lean
import Hilbert21
open Hilbert21

example : NoRealization := bolibrukh_noRealization
example : ∀ P Q X : Mat, ¬ LoopRealization P Q X matB matA matC :=
  bolibrukh_noRealization
example : ¬ (∀ (A B C : Mat), CompatibleMonodromy A B C →
    ∃ P Q X, LoopRealization P Q X B A C) :=
  strongRiemannHilbert_false
```

In the last statement, compatibility means that all 3 matrices are invertible and $ABC=I$. We also prove that the fixed triple satisfies these conditions. The statement draws no conclusion about formulations that allow extra singularities or nontrivial vector bundles.

## Scope of the proof

**01 Problem** takes $P,Q$ to be arbitrary complex matrices of size 4 and sets $F(z)=P/z+Q/(z-1)$. For a line segment avoiding both poles, `SegmentTransport` asserts the existence of a curve that is continuous on the closed interval, satisfies the equation in its interior, and has the prescribed endpoint values. We prove that the specified paths avoid the poles and establish one-sided differentiability at the endpoints, uniqueness, subdivision and concatenation, reversal, right multiplication by a constant matrix, and preservation of invertibility.

The 3 loops share the same invertible initial value $X$. Their vertices are $u=i,\ d=-i,\ l=-1,\ m=1/2,\ r=2$.

| Pole | Vertices in order | Final value | Local exponent |
|---|---|---|---|
| $0$ | $u,l,d,m,u$ | $XB$ | $0$ |
| $1$ | $u,m,d,r,u$ | $XA$ | $0$ |
| $\infty$ | $u,r,d,l,u$ | $XC$ | $1/2$ |

`LoopRealization.product` derives $C(AB)=I$ from the 3 transports. `LoopRealization.crossings` gives 3 paths with a common final value in the lower half-plane, and `realization_iff_crossings` establishes the equivalence by proving the converse as well. This fixes the order of the comparison matrices $I,B,AB$ used to glue solutions on the half-planes.

For the fixed matrices `matA`, `matB`, and `matC`, we prove $ABC=CAB=I$, invertibility, preservation of the first coordinate 2-plane, and that both the full determinant and the determinant of the leading block of size 2 equal 1. For $T_G=\exp(-2\pi i\alpha)G-I$, we also prove $T_G^4=0$ and $T_G^3\ne 0$ in each case. The result `matABC_data` collects all these facts.

## How the contradiction arises

1. We construct fundamental solutions on the upper and lower half-planes by iterated integration on disks. Uniqueness along line segments and connectedness of each interval on the real axis give the respective comparison matrices $I,B,AB$.
2. We choose 1 minor of the first 2 columns that is nonzero at the base point. Squaring it and dividing by the full determinant gives local expressions that glue to a function $f$. The ratios agree because the comparison matrices preserve the first coordinate 2-plane and the 2 determinants both equal 1.
3. We use the same pair of rows in the local expressions at the 3 poles. The correction factors for the ratio are $1/9,1,1/16$, respectively. We bound the growth of the matrix made single-valued by a logarithmic factor and obtain integer orders $m_0\ge m_1\ge m_2\ge m_3$ for the 4 columns and an invertible matrix of leading coefficients.
4. Since the exponent $e=m_0+m_1-m_2-m_3$ of the ratio is nonnegative, the ratio extends holomorphically across the 2 finite poles and has a finite limit at infinity. Liouville’s theorem makes $f$ constant. Its nonzero value at the base point forces $e=0$ at every pole, so the orders of all 4 columns coincide at each pole.
5. The traces of the residues $P,Q,-P-Q$ are $4n_0,4n_1,4n_\infty+2$, respectively. Their sum vanishes, giving $4(n_0+n_1+n_\infty)+2=0$, which contradicts integrality.

## Modules and measured line counts

Modules 01 and 02 preserve the Wave 1 sources byte for byte. We added the remaining modules in the order 03, 06, 07, 09, 11, 04, 10, 12, 05, 08, 13, 14. We added 1 module at a time, waiting for `lake build` to succeed after each addition before incorporating the next. [ARCHITECTURE.md](ARCHITECTURE.md) lists the direct dependencies and the types of the main theorems.

| ID | File | Lines | Theorems | Explicit declarations | Main content |
|---|---|---:|---:|---:|---|
| 01 | [Problem.lean](Hilbert21/Problem.lean) | 1,434 | 171 | 201 | Transport, compatibility, realization, fixed matrices |
| 02 | [MatrixCalculus.lean](Hilbert21/MatrixCalculus.lean) | 1,100 | 182 | 191 | Entries, derivatives, inverses, constancy, norms, minors |
| 03 | [DiskPicard.lean](Hilbert21/DiskPicard.lean) | 162 | 6 | 7 | Fundamental and dual solutions on a disk |
| 04 | [HalfPlane.lean](Hilbert21/HalfPlane.lean) | 144 | 9 | 16 | Solutions on open sets covering nonpolar points above and below the real axis |
| 05 | [Transport.lean](Hilbert21/Transport.lean) | 97 | 3 | 5 | Normalized comparisons on the three intervals |
| 06 | [RationalData.lean](Hilbert21/RationalData.lean) | 92 | 3 | 8 | 3 constant bases and their determinants |
| 07 | [LogFactor.lean](Hilbert21/LogFactor.lean) | 143 | 19 | 24 | Logarithmic factors, product rule, differentiation, differences between branches |
| 08 | [LocalGauge.lean](Hilbert21/LocalGauge.lean) | 119 | 4 | 9 | Single-valued invertible local matrix and its equation |
| 09 | [Growth.lean](Hilbert21/Growth.lean) | 138 | 6 | 8 | Radial estimates and meromorphicity |
| 10 | [ColumnOrders.lean](Hilbert21/ColumnOrders.lean) | 179 | 6 | 10 | Integer orders, nonzero leading columns, recurrence |
| 11 | [LeadingBasis.lean](Hilbert21/LeadingBasis.lean) | 147 | 2 | 3 | Independence of leading columns and trace |
| 12 | [MinorRatio.lean](Hilbert21/MinorRatio.lean) | 51 | 5 | 6 | Transformation, nonvanishing, and factorization of the minor ratio |
| 13 | [ThreeCharts.lean](Hilbert21/ThreeCharts.lean) | 319 | 10 | 19 | Global scalar function and local data at 3 points |
| 14 | [Obstruction.lean](Hilbert21/Obstruction.lean) | 170 | 8 | 9 | `NoRealization` and negation of the universal statement |
| | **Total** | **4,295** | **434** | **516** | Including blank lines and comments |

Adding the 16 lines of the umbrella file `Hilbert21.lean` to the table gives 4,311 lines of Lean source in total.

## Verification record

Verification ran on 2026-12-27 on Linux x86_64 with Lean and Mathlib both at `v4.37.0`. [audit_log.txt](audit_log.txt) contains the final successful log for each module addition, source hashes, and check results.

| Check | Measured result |
|---|---|
| `lake build` | Project rebuild in 120.49 seconds, 0 errors, 0 warnings |
| Specification and dependencies | SHA-256 hashes matched for 01 and 02, direct dependencies matched for all 14 modules, and all 16 external client examples passed |
| Checks of the axioms | Ran `#print axioms` on all 516 explicit declarations and `Lean.collectAxioms` on 812 kernel constants, including generated ones |
| Union of the sets of axioms used | Only `propext`, `Classical.choice`, and `Quot.sound`. Checking the client and the axioms took 189.95 seconds |
| `leanchecker` | All 14 modules passed rechecking. The individual processes took 336.54 seconds in total |
| Prohibited words | 0 exact matches for the 5 specified words across the 25 distributed files |

For the final audit, we extracted the source from the ZIP into a fresh directory with no prebuilt files from the project itself. Direct dependency downloads from GitHub encountered a TLS certificate error, so the verification environment used a local Lake configuration pointing to the same source versions and dependency cache. The timings exclude the initial download and a full rebuild of Mathlib.

- The Lean commit is `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.
- `lake-manifest.json` pins the [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and 8 transitive dependencies. The distribution contains no local path settings or prebuilt files.
- `leanchecker` replays the new declarations in each module’s environment with its imports already loaded. Rechecking all declarations in the dependencies is outside the scope of this check.

## Reproducing the checks

With Elan and Python 3 installed, change to the extracted `hilbert21-bolibrukh` directory and run the commands below. The initial cache download can be limited to the directly imported Mathlib modules and their dependencies.

```bash
mapfile -t mods < <(awk '/^public import Mathlib[.]/ {print $3}' Hilbert21/*.lean | sort -u)
lake exe cache get "${mods[@]}"
python3 scripts/audit.py
```

[scripts/audit.py](scripts/audit.py) runs `lake build` as part of the audit. It scans for prohibited words in the documentation, scripts, and logs as well as the source, excluding `.lake`, `.git`, and Python caches. It counts explicit theorems, definitions, abbreviations, and structures according to their source namespaces, then compares them with the list of axioms reported for each declaration from an external client using `import Hilbert21`. The script exits with a nonzero status if any audit targets are missing, if any unapproved axioms occur, or if compilation or rechecking fails.

The [CI configuration](.github/workflows/ci.yml) runs the same checks. No remote GitHub Actions run, repository push, pull request, or Palomar submission was made as part of this verification.

## Sources and license

- The construction follows the rank-4 example with 3 singularities in `audit/H21.md` from Batch 8.
- [Gontsov–Poberezhnyi, 2008, Example 1, pp. 616–617](https://doi.org/10.1070/RM2008v063n04ABEH004547)
- [Apache License 2.0](LICENSE)
