# OEIS A363110: Modular Rationality, Universal Periodicity, and Resolution of the Modulo-4 Conjectures

[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0--rc2-blue.svg)](lean-toolchain)

A self-contained Lean 4 (`v4.35.0-rc2`, Mathlib `v4.35.0-rc2`) formalization and companion AMS LaTeX article resolving both open modulo-4 periodicity conjectures posed by Paul D. Hanna on June 2, 2023 for [OEIS A363110](https://oeis.org/A363110) and developing a complete modular-rationality and periodicity theory for its ordinary generating function across all positive integer moduli.

## Problem and Main Results

Sequence A363110 (`1, 1, 2, 4, 10, 28, 88, 306, 1158, 4730, 20722, 96776, ...`) is defined by the ordinary generating function

```text
A(x) = sum_{n >= 0} a(n) x^n
     = sum_{n >= 0} x^n * prod_{k = 1..n} (k + (n - k + 1) x) / (1 + k x + (n - k + 1) x^2)
```

in `Z[[x]]`. Hanna conjectured that for every integer `n > 0`:

1. `a(6*n + k) == 0 (mod 4)` for `k in {0, 5}`;
2. `a(6*n + k) == 2 (mod 4)` for `k in {1, 2, 3, 4}`.

Both conjectures are proved unconditionally (`OeisA363110.hanna_conjecture_one`, `OeisA363110.hanna_conjecture_two`, `OeisA363110.hanna_conjectures`) as special cases of a general algebraic theory of the reductions `A_m(x) = A(x) mod m` in `(Z/mZ)[[x]]`:

- **All-modulus rationality** (`OeisA363110.lean#L670`, `OeisA363110.lean#L697`): for every `m >= 1`, partitioning the summation index modulo `m` expresses `A_m(x)` as an `m`-term sum of geometric block series `U_{m,a}(x) / V_{m,a}(x)` whose denominators have constant term `1`, so `A_m(x)` is rational over `Z/mZ`.
- **Universal prime collapse, sharp numerator degree, and pure periodicity** (`OeisA363110.lean#L1003`, `OeisA363110.lean#L1098`, `OeisA363110.lean#L1812`, `OeisA363110.lean#L1866`, `OeisA363110.lean#L1884`, `OeisA363110.lean#L1907`): for every prime `p`, all `p` block denominators collapse simultaneously to `V_p(x) = 1 - sum_{j = p-1..2p-2} x^j`. For every odd prime `p`, `U_p(x) = V_p(x) A_p(x)` has exact degree `2p - 3` and leading coefficient `(p + 1) / 2` in `F_p`, yielding the sharp order-`(2p - 2)` recurrence `a(n) == sum_{j = p-1..2p-2} a(n - j) (mod p)` for all `n >= 2p - 2` (failing by `(p + 1) / 2` at `n = 2p - 3`) and pure periodicity of `(a(n) mod p)_{n >= 0}` from `n = 0`.
- **Prime-power lifting, denominator shift invariance, and universal periodicity** (`OeisA363110.lean#L2168`, `OeisA363110.lean#L2865`, `OeisA363110.lean#L3211`, `OeisA363110.lean#L3238`, `OeisA363110.lean#L3375`): for every prime `p` and `r >= 1`, `Vtilde_{p,p^r}(x)^{r p^{r-1}} A_{p^r}(x)` is a polynomial over `Z/p^r Z`, the block denominators satisfy `V_{p^r, a+p}(x) = V_{p^r, a}(x)` for all `a >= 0` (via a Newton-Girard power-sum induction modulo `p^r`), any period `T_p` of `V_p(x)` lifts to an explicit period `T_p p^{3r-2}` (in particular `3 * 2^{3r-2}` modulo `2^r`), and `(a(n) mod m)_{n >= 0}` is ultimately periodic for every `m >= 1`.
- **Sharp cyclotomic 2-adic rationality, resolution of Hanna's conjectures, and 2-adic stratification** (`OeisA363110.lean#L5019`, `OeisA363110.lean#L5096`, `OeisA363110.lean#L5116`, `OeisA363110.lean#L5130`, `OeisA363110.lean#L5148`, `OeisA363110.lean#L5331`, `OeisA363110.lean#L5349`, `OeisA363110.lean#L5388`, `OeisA363110.lean#L5416`, `OeisA363110.lean#L5485`): with `Phi_3(x) = 1 + x + x^2`, one has `A_2(x) = 1 + x`, `Phi_3^2 A_4 = Q_4` (deg `7`), `Phi_3^3 A_8 = Q_8` (deg `11`), `Phi_3^3 A_{16} = Q_{16}` (deg `13`), and `Phi_3^5 A_{32} = Q_{32}` (deg `19`), with exact minimal period-preperiod pairs `(1, 2)`, `(6, 4)`, `(12, 6)`, `(24, 8)`, `(48, 10)`. This resolves both conjectures of Hanna, establishes the supercongruence `a(6n + 5) == 8 (mod 16)` for `n > 0`, and determines `v_2(a(n))` on `47` of the `48` residue classes modulo `48` (`v_2 = 1, 2, 3, 4` on `32, 4, 10, 1` classes) with `32 | a(48n + 18)` on the remaining class.
- **Odd-modulus laws, nonvanishing on 239/240 of N, parametric identities, and initial terms** (`OeisA363110.lean#L3494`, `OeisA363110.lean#L3542`, `OeisA363110.lean#L3591`, `OeisA363110.lean#L3642`, `OeisA363110.lean#L3655`, `OeisA363110.lean#L3671`, `OeisA363110.lean#L5537`, `OeisA363110.lean#L5618`, `OeisA363110.lean#L5641`, `OeisA363110.lean#L5674`, `OeisA363110.lean#L5695`, `OeisA363110.lean#L5704`, `OeisA363110.lean#L5750`, `OeisA363110.lean#L5796`, `OeisA363110.lean#L5838`, `OeisA363110.lean#L5854`, `OeisA363110.lean#L5888`, `OeisA363110.lean#L5906`, `OeisA363110.lean#L6105`): exact rational forms and minimal period-preperiod pairs `(24, 0)` mod `3` (`8` zeros), `(72, 1)` mod `9` (not purely periodic), and `(120, 0)` mod `5` (`24` zeros), infinite-family periods `24 * 3^{3r-2}` mod `3^r` and `120 * 5^{3r-2}` mod `5^r`, unconditional nonvanishing `a(n) != 0` for all `n != 210 (mod 240)`, all three parametric telescoping identities recorded by Hanna, quadratic factor pairing, the labeled-rooted-tree (OEIS A067948 / A000169) row-polynomial factorization, and initial values `a(0)` through `a(8)`.

## Key Declarations

| Declaration | Location | Role |
| :--- | :--- | :--- |
| `OeisA363110.seqA` | `OeisA363110.lean#L67` | Integer sequence `a(n)` (OEIS A363110) |
| `OeisA363110.ogfA`, `OeisA363110.ogfMod` | `OeisA363110.lean#L71`, `OeisA363110.lean#L75` | Ordinary generating function `A(x)` and mod-`m` reduction `A_m(x)` |
| `OeisA363110.ogfMod_all_rational` | `OeisA363110.lean#L697` | Rationality of `A_m(x)` over `Z/mZ` for every `m >= 1` |
| `OeisA363110.ogfMod_prime_rational` | `OeisA363110.lean#L1098` | Prime collapse `V_p(x) A_p(x) = U_p(x)` for every prime `p` |
| `OeisA363110.primeNumPoly_natDegree_and_leadingCoeff` | `OeisA363110.lean#L1812` | Exact degree `2p - 3` and leading term `(p + 1) / 2` of `U_p(x)` (`p >= 3`) |
| `OeisA363110.seqA_mod_prime_purely_periodic` | `OeisA363110.lean#L1907` | Pure periodicity of `a(n) mod p` for every odd prime `p` |
| `OeisA363110.ogfMod_prime_pow_rational` | `OeisA363110.lean#L2168` | Prime-power rationality with denominator `Vtilde_{p,p^r}^{r p^{r-1}}` |
| `OeisA363110.blockDenPoly_prime_pow_periodic` | `OeisA363110.lean#L2865` | Period-`p` shift invariance `V_{p^r, a+p}(x) = V_{p^r, a}(x)` |
| `OeisA363110.seqA_mod_all_ultimately_periodic` | `OeisA363110.lean#L3375` | Ultimate periodicity of `a(n) mod m` for every `m >= 1` |
| `OeisA363110.ogfMod_thirtyTwo_rational` | `OeisA363110.lean#L5019` | Sharp cyclotomic identity `Phi_3(x)^5 A_{32}(x) = Q_{32}(x)` |
| `OeisA363110.hanna_conjectures` | `OeisA363110.lean#L5388` | Combined resolution of Hanna's modulo-4 conjectures for OEIS A363110 |
| `OeisA363110.ogfMod_nine_rational` | `OeisA363110.lean#L5537` | Sharp mod-`9` rationality `(1 - x^2 - x^3 - x^4)^2 A_9(x) = Q_9(x)` |
| `OeisA363110.ogfMod_five_rational` | `OeisA363110.lean#L5750` | Exact mod-`5` rationality `V_5(x) A_5(x) = U_5(x)` |
| `OeisA363110.seqA_ne_zero_of_mod_twoForty` | `OeisA363110.lean#L5906` | Unconditional nonvanishing `a(n) != 0` for `n != 210 (mod 240)` |

All 21 tactic-free public definitions (`OeisA363110.lean#L56` through `OeisA363110.lean#L175`) and all 53 exported theorems (`OeisA363110.lean#L670` through `OeisA363110.lean#L6105`) are cataloged in `formalization.yaml`, `comparator.json`, and Section 6.3 (Table 5) of `paper/oeis_a363110.pdf`.

## Repository Layout

- `OeisA363110.lean` (6,148 lines): complete formalization with 3 public Mathlib imports (`Mathlib.NumberTheory.Padics.PadicVal.Basic`, `Mathlib.NumberTheory.Wilson`, `Mathlib.RingTheory.PowerSeries.Inverse`), 21 public definitions, 53 exported theorems, and 209 private helper declarations (283 declarations total).
- `Challenge.lean` and `Solution.lean`: comparator interface stating the 21 public definitions and 53 exported theorem signatures without proof and re-exporting `OeisA363110`.
- `comparator.json`: kernel-level verification manifest for `comparator` (including `nanoda_lib`) listing all 53 exported theorems and permitting solely `propext`, `Quot.sound`, and `Classical.choice`.
- `formalization.yaml`: machine-validated `v0.4` formalization metadata and alignment specification.
- `paper/oeis_a363110.tex` and `paper/oeis_a363110.pdf`: self-contained 23-page AMS LaTeX exposition and compiled PDF.
- `scripts/`, `test/`, `docbuild/`, `.github/workflows/`: source hygiene checks, `formalization.yaml` validator and test suite, `doc-gen4` configuration, and CI workflows.

## Verification

Build the formalization and run the strict Mathlib linter suite and static checks:

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py OeisA363110.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
./scripts/verify-comparator.sh
```

Every exported theorem compiles under `leanprover/lean4:v4.35.0-rc2` with `-DwarningAsError=true` and the Mathlib standard linter set at default heartbeat and recursion-depth limits, with zero `sorry`, zero `decide` or `native_decide`, zero `set_option`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
