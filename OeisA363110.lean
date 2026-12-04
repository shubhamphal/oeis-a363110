module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Modular Rationality, Supercongruences, and Universal Periodicity for OEIS A363110

Paul D. Hanna (OEIS A363110, June 2, 2023) introduced the integer sequence `(a(n))_{n >= 0}` with
ordinary generating function
`A(x) = sum_{n >= 0} x^n * prod_{k=1..n} (k + (n - k + 1)*x) / (1 + k*x + (n - k + 1)*x^2)`
in `Z[[x]]`, beginning `1, 1, 2, 4, 10, 28, 88, 306, 1158, 4730, 20722, 96776, ...`, and
conjectured two modulo-`4` congruences of period `6`:
1. `a(6*n + k) == 0 (mod 4)` for all `n > 0` and `k in {0, 5}`,
2. `a(6*n + k) == 2 (mod 4)` for all `n > 0` and `k in {1, 2, 3, 4}`.

We prove both conjectures and establish a general `p`-adic and modular rationality theory for
`A(x)`:
1. For every integer `m >= 1`, partitioning the defining sum into the `m` residue classes
   `n = a + q*m` sums each class in closed geometric form to a rational series
   `blockNumPoly m a / blockDenPoly m a` over `ZMod m` with unit denominator.
2. For every prime `p`, Fermat evaluation collapses all `p` residue-class denominators to the
   single `a`-independent polynomial `V_p(x) = 1 - sum_{j=p-1..2*p-2} x^j`, giving
   `V_p(x) * A(x) = U_p(x)` over `ZMod p`. For every odd prime `p`, a combination of Wilson's
   theorem, Newton's quadratic symmetric-function identity, and double-sum interchange proves that
   `deg(U_p) = 2*p - 3 < 2*p - 2` with leading coefficient `(p + 1) / 2`, yielding the sharp
   universal linear recurrence `a(n) == sum_{j=p-1..2*p-2} a(n - j) (mod p)` for all
   `n >= 2*p - 2` and pure periodicity from `n = 0`, with exact minimal pure periods `24`
   modulo `3` (zero count `8 / 24`) and `120` modulo `5` (zero count `24 / 120`).
3. For every prime `p` and `r >= 1`, `blockDenPoly (p^r) (a + p) = blockDenPoly (p^r) a`
   (reducing the `p^r` block denominators to at most `p` distinct polynomials) and
   `V_p(x)^(r * p^(r - 1)) * A(x)` is a polynomial over `ZMod (p^r)`, yielding explicit period
   `T_p * p^(3*r - 2)` whenever `V_p(x) | (x^(T_p) - 1)` over `ZMod p`, exact minimal period
   `72` with preperiod `1` modulo `9`, and rationality together with ultimate periodicity of
   `(a(n) mod m)_{n >= 0}` for every integer `m >= 1`.
4. Modulo `2, 4, 8, 16, 32`, `A(x)` collapses to explicit cyclotomic rational functions with
   denominators `(1 + x + x^2)^s` (`s = 0, 2, 3, 3, 5`) and exact minimal period-preperiod pairs
   `(1, 2), (6, 4), (12, 6), (24, 8), (48, 10)`, proving Hanna's conjectures `(1)` and `(2)`, the
   exact `2`-adic valuations `v_2(a(6*n + k)) = 1` (`n >= 1, k in {1, 2, 3, 4}`),
   `v_2(a(6*n + 5)) = 3` (`n >= 1`), `v_2(a(12*n)) = 2` (`n >= 1`), `v_2(a(24*n + 6)) = 3`,
   `v_2(a(48*n + 42)) = 4`, the divisibility `32 | a(48*n + 18)`, and unconditional nonvanishing
   `a(n) != 0` for all `n` with `n mod 240 != 210` (`239 / 240` of all natural numbers).
5. We also formalize Hanna's three parametric rational product-sum identities over arbitrary
   commutative rings, the quadratic factor-pairing identity, the labeled-rooted-tree numerator
   polynomial representation (shifted OEIS A067948), and exact initial terms `a(0)` through `a(8)`.
-/

@[expose] public section

namespace OeisA363110

/-! ## Public definitions -/

/-- The `(j, k)` rational factor `(k + (j - k + 1)*x) / (1 + k*x + (j - k + 1)*x^2)` in `Z[[x]]`. -/
noncomputable def factorSeries (j k : ℕ) : PowerSeries ℤ :=
  (PowerSeries.C (k : ℤ) + PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X) *
    Ring.inverse
      (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
        PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2)

/-- The `j`-th product summand `x^j * prod_{k=1..j} factorSeries j k` in `Z[[x]]`. -/
noncomputable def termSeries (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ j * (Finset.Icc 1 j).prod (factorSeries j)

/-- The `n`-th term `a(n)` of OEIS A363110 (offset `0`). -/
noncomputable def seqA (n : ℕ) : ℤ :=
  PowerSeries.coeff n ((Finset.range (n + 1)).sum termSeries)

/-- The ordinary generating function `A(x) = sum_{n >= 0} a(n) * x^n` in `Z[[x]]`. -/
noncomputable def ogfA : PowerSeries ℤ :=
  PowerSeries.mk seqA

/-- The reduction `A(x) mod m` in `(Z/mZ)[[x]]`. -/
noncomputable def ogfMod (m : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.map (Int.castRingHom (ZMod m)) ogfA

/-- Numerator polynomial `U_{m, a}(x)` over `ZMod m` for the residue-class subseries
`sum_{q >= 0} termSeries (a + q*m) mod m`. -/
noncomputable def blockNumPoly (m a : ℕ) : Polynomial (ZMod m) :=
  Polynomial.X ^ a *
    ((Finset.Icc 1 a).prod fun k =>
      Polynomial.C (k : ZMod m) +
        Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X) *
    ((Finset.Icc (a + 1) m).prod fun k =>
      1 + Polynomial.C (k : ZMod m) * Polynomial.X +
        Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X ^ 2)

/-- Denominator polynomial `V_{m, a}(x)` over `ZMod m` for the residue-class subseries
`sum_{q >= 0} termSeries (a + q*m) mod m`. -/
noncomputable def blockDenPoly (m a : ℕ) : Polynomial (ZMod m) :=
  ((Finset.Icc 1 m).prod fun k =>
    1 + Polynomial.C (k : ZMod m) * Polynomial.X +
      Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X ^ 2) -
    Polynomial.X ^ m *
      ((Finset.Icc 1 m).prod fun k =>
        Polynomial.C (k : ZMod m) +
          Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X)

/-- The universal prime denominator polynomial `V_p(x) = 1 - sum_{j=p-1..2*p-2} x^j` over
`ZMod p`. -/
noncomputable def primeDenPoly (p : ℕ) : Polynomial (ZMod p) :=
  1 - (Finset.Icc (p - 1) (2 * p - 2)).sum fun j => Polynomial.X ^ j

/-- The prime numerator polynomial `U_p(x) = sum_{a=0..p-1} blockNumPoly p a` over `ZMod p`. -/
noncomputable def primeNumPoly (p : ℕ) : Polynomial (ZMod p) :=
  (Finset.range p).sum (blockNumPoly p)

/-- Integer lift `1 - sum_{j=p-1..2*p-2} x^j` of the prime denominator over `ZMod m`. -/
noncomputable def primeDenLiftPoly (p m : ℕ) : Polynomial (ZMod m) :=
  1 - (Finset.Icc (p - 1) (2 * p - 2)).sum fun j => Polynomial.X ^ j

/-- The third cyclotomic polynomial `Phi_3(x) = 1 + x + x^2` over a commutative ring `R`. -/
noncomputable def cyclotomicThree (R : Type*) [CommRing R] : Polynomial R :=
  1 + Polynomial.X + Polynomial.X ^ 2

/-- Closed-form degree-`7` numerator of `Phi_3(x)^2 * A(x)` over `ZMod 4`. -/
noncomputable def modFourNumPoly : Polynomial (ZMod 4) :=
  1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 +
    Polynomial.X ^ 5 + 2 * Polynomial.X ^ 7

/-- Closed-form degree-`11` numerator of `Phi_3(x)^3 * A(x)` over `ZMod 8`. -/
noncomputable def modEightNumPoly : Polynomial (ZMod 8) :=
  1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 4 +
    Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 +
    2 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 11

/-- Closed-form degree-`13` numerator of `Phi_3(x)^3 * A(x)` over `ZMod 16`. -/
noncomputable def modSixteenNumPoly : Polynomial (ZMod 16) :=
  1 + 4 * Polynomial.X + 11 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 +
    9 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 + 10 * Polynomial.X ^ 8 +
    10 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 11 + 8 * Polynomial.X ^ 12 +
    8 * Polynomial.X ^ 13

/-- Closed-form degree-`19` numerator of `Phi_3(x)^5 * A(x)` over `ZMod 32`. -/
noncomputable def modThirtyTwoNumPoly : Polynomial (ZMod 32) :=
  1 + 6 * Polynomial.X + 22 * Polynomial.X ^ 2 + 27 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 4 +
    6 * Polynomial.X ^ 5 + 12 * Polynomial.X ^ 6 + 31 * Polynomial.X ^ 7 + 5 * Polynomial.X ^ 8 +
    4 * Polynomial.X ^ 9 + 20 * Polynomial.X ^ 10 + 13 * Polynomial.X ^ 11 +
    30 * Polynomial.X ^ 12 + 30 * Polynomial.X ^ 13 + 28 * Polynomial.X ^ 15 +
    8 * Polynomial.X ^ 16 + 8 * Polynomial.X ^ 17 + 16 * Polynomial.X ^ 19

/-- Closed-form degree-`8` numerator of `(1 - x^2 - x^3 - x^4)^2 * A(x)` over `ZMod 9`. -/
noncomputable def modNineNumPoly : Polynomial (ZMod 9) :=
  1 + Polynomial.X + 3 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 5 + Polynomial.X ^ 7 +
    6 * Polynomial.X ^ 8

/-- Ultimate periodicity predicate: `a(n + T) == a(n) (mod m)` for every `n >= n0`. -/
def IsPeriodicModFrom (m T n0 : ℕ) : Prop :=
  ∀ n : ℕ, n0 ≤ n → seqA (n + T) ≡ seqA n [ZMOD (m : ℤ)]

/-- Exact minimal ultimate period `T >= 1` and exact minimal preperiod `n0` for `a(n) mod m`. -/
def IsMinimalPeriodMod (m T n0 : ℕ) : Prop :=
  0 < T ∧
    IsPeriodicModFrom m T n0 ∧
    (∀ T' : ℕ, 0 < T' → T' < T → ∀ N : ℕ, ¬ IsPeriodicModFrom m T' N) ∧
    (∀ n0' : ℕ, n0' < n0 → ¬ IsPeriodicModFrom m T n0')

/-- The numerator row polynomial `P_n(x) = prod_{k=1..n} (k + (n - k + 1)*x)` in `Z[x]`, whose
coefficients give row `n + 1` of the labeled-rooted-tree triangle OEIS A067948. -/
noncomputable def treeRowPoly (n : ℕ) : Polynomial ℤ :=
  (Finset.Icc 1 n).prod fun k =>
    Polynomial.C (k : ℤ) + Polynomial.C ((n - k + 1 : ℕ) : ℤ) * Polynomial.X

/-- General `j`-th parametric product summand
`x^j * prod_{k=1..j} (u_k + v_k*x) / (1 + u_k*x + v_k*x^2)` over a commutative ring `R`. -/
noncomputable def paramTerm (R : Type*) [CommRing R] (u v : ℕ → R) (j : ℕ) : PowerSeries R :=
  PowerSeries.X ^ j *
    (Finset.Icc 1 j).prod fun k =>
      (PowerSeries.C (u k) + PowerSeries.C (v k) * PowerSeries.X) *
        Ring.inverse
          (1 + PowerSeries.C (u k) * PowerSeries.X + PowerSeries.C (v k) * PowerSeries.X ^ 2)

/-- Formal sum `sum_{j >= 0} paramTerm R u v j` in `R[[x]]`. -/
noncomputable def paramSeries (R : Type*) [CommRing R] (u v : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff n ((Finset.range (n + 1)).sum (paramTerm R u v))

/-! ## Section 1: Power-series units, geometric series, and residue-block decomposition -/

private lemma isUnit_of_coeff_zero_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.coeff 0 f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  exact isUnit_one

private lemma mul_ringInverse_of_coeff_zero_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.coeff 0 f = 1) : f * Ring.inverse f = 1 :=
  Ring.mul_inverse_cancel f (isUnit_of_coeff_zero_one hf)

private lemma ringInverse_mul_of_coeff_zero_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.coeff 0 f = 1) : Ring.inverse f * f = 1 :=
  Ring.inverse_mul_cancel f (isUnit_of_coeff_zero_one hf)

private lemma eq_of_mul_left_coeff_zero_one {R : Type*} [CommRing R] {u f g : PowerSeries R}
    (hu : PowerSeries.coeff 0 u = 1) (h : u * f = u * g) : f = g := by
  calc
    f = 1 * f := (one_mul f).symm
    _ = Ring.inverse u * u * f := by rw [ringInverse_mul_of_coeff_zero_one hu]
    _ = Ring.inverse u * (u * f) := mul_assoc _ _ _
    _ = Ring.inverse u * (u * g) := by rw [h]
    _ = Ring.inverse u * u * g := (mul_assoc _ _ _).symm
    _ = 1 * g := by rw [ringInverse_mul_of_coeff_zero_one hu]
    _ = g := one_mul g

private lemma map_ringInverse_of_coeff_zero_one {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : PowerSeries R} (hf : PowerSeries.coeff 0 f = 1) :
    PowerSeries.map φ (Ring.inverse f) = Ring.inverse (PowerSeries.map φ f) := by
  have hmf : PowerSeries.coeff 0 (PowerSeries.map φ f) = 1 := by
    rw [PowerSeries.coeff_map, hf, map_one]
  apply eq_of_mul_left_coeff_zero_one hmf
  rw [← map_mul, mul_ringInverse_of_coeff_zero_one hf, map_one,
    mul_ringInverse_of_coeff_zero_one hmf]

private noncomputable def quadDen (R : Type*) [CommRing R] (u v : R) : PowerSeries R :=
  1 + PowerSeries.C u * PowerSeries.X + PowerSeries.C v * PowerSeries.X ^ 2

private noncomputable def linNum (R : Type*) [CommRing R] (u v : R) : PowerSeries R :=
  PowerSeries.C u + PowerSeries.C v * PowerSeries.X

private noncomputable def ratFac (R : Type*) [CommRing R] (u v : R) : PowerSeries R :=
  linNum R u v * Ring.inverse (quadDen R u v)

private lemma coeff_zero_quadDen {R : Type*} [CommRing R] (u v : R) :
    PowerSeries.coeff 0 (quadDen R u v) = 1 := by
  simp [quadDen, PowerSeries.coeff_zero_eq_constantCoeff]

private lemma quadDen_mul_ratFac {R : Type*} [CommRing R] (u v : R) :
    quadDen R u v * ratFac R u v = linNum R u v := by
  unfold ratFac
  calc
    quadDen R u v * (linNum R u v * Ring.inverse (quadDen R u v))
        = linNum R u v * (quadDen R u v * Ring.inverse (quadDen R u v)) := by ring
    _ = linNum R u v * 1 := by rw [mul_ringInverse_of_coeff_zero_one (coeff_zero_quadDen u v)]
    _ = linNum R u v := mul_one _

private lemma map_ratFac {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) :
    PowerSeries.map φ (ratFac R u v) = ratFac S (φ u) (φ v) := by
  unfold ratFac linNum
  rw [map_mul, map_ringInverse_of_coeff_zero_one φ (coeff_zero_quadDen u v)]
  simp [quadDen]

private lemma poly_coe_sum {R ι : Type*} [CommSemiring R] (S : Finset ι)
    (f : ι → Polynomial R) :
    ((S.sum f : Polynomial R) : PowerSeries R) = S.sum fun i => (f i : PowerSeries R) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := R)) f S

private lemma poly_coe_prod {R ι : Type*} [CommSemiring R] (S : Finset ι)
    (f : ι → Polynomial R) :
    ((S.prod f : Polynomial R) : PowerSeries R) = S.prod fun i => (f i : PowerSeries R) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := R)) f S

private lemma poly_coeff_X_mul {R : Type*} [Semiring R] (p : Polynomial R) (n : ℕ) :
    (Polynomial.X * p).coeff n = if n = 0 then 0 else p.coeff (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

private lemma coeff_of_X_pow_mul_lt {R : Type*} [CommRing R] {n j : ℕ} (h : n < j)
    (f : PowerSeries R) : PowerSeries.coeff n (PowerSeries.X ^ j * f) = 0 := by
  exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (PowerSeries.X ^ j) f)) n h

private lemma coeff_paramSeries_eq_sum {R : Type*} [CommRing R] (u v : ℕ → R) {n M : ℕ}
    (hM : n < M) :
    PowerSeries.coeff n (paramSeries R u v) =
      PowerSeries.coeff n ((Finset.range M).sum (paramTerm R u v)) := by
  rw [paramSeries, PowerSeries.coeff_mk, map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ M))
  intro j _ hj
  rw [Finset.mem_range] at hj
  exact coeff_of_X_pow_mul_lt (by omega : n < j) _

private lemma coeff_termSeries_of_lt {n j : ℕ} (h : n < j) :
    PowerSeries.coeff n (termSeries j) = 0 :=
  coeff_of_X_pow_mul_lt h _

private lemma coeff_ogfA_eq_sum {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n ogfA = PowerSeries.coeff n ((Finset.range M).sum termSeries) := by
  rw [ogfA, PowerSeries.coeff_mk, seqA, map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ M))
  intro j _ hj
  rw [Finset.mem_range] at hj
  exact coeff_termSeries_of_lt (by omega)

private lemma coeff_ogfMod (m n : ℕ) :
    PowerSeries.coeff n (ogfMod m) = (seqA n : ZMod m) := by
  simp [ogfMod, ogfA]

private lemma ogfMod_castHom {m d : ℕ} (hd : d ∣ m) :
    PowerSeries.map (ZMod.castHom hd (ZMod d)) (ogfMod m) = ogfMod d := by
  ext n
  simp [ogfMod, ogfA]

private lemma poly_coe_coeff_zero {R : Type*} [CommRing R] (P : Polynomial R) :
    PowerSeries.coeff 0 (P : PowerSeries R) = P.coeff 0 :=
  Polynomial.coeff_coe P 0

private noncomputable def formalGeom {R : Type*} [CommRing R] (s : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n ((Finset.range (n + 1)).sum fun q => s ^ q)

private lemma coeff_pow_of_X_pow_dvd {R : Type*} [CommRing R] {s : PowerSeries R} {m : ℕ}
    (hs : PowerSeries.X ^ m ∣ s) {n q : ℕ} (h : n < m * q) :
    PowerSeries.coeff n (s ^ q) = 0 := by
  have hdvd : PowerSeries.X ^ (m * q) ∣ s ^ q := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hs q
  exact (PowerSeries.X_pow_dvd_iff.mp hdvd) n h

private lemma coeff_formalGeom_eq_sum {R : Type*} [CommRing R] {s : PowerSeries R} {m : ℕ}
    (hm : 1 ≤ m) (hs : PowerSeries.X ^ m ∣ s) {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n (formalGeom s) =
      PowerSeries.coeff n ((Finset.range M).sum fun q => s ^ q) := by
  rw [formalGeom, PowerSeries.coeff_mk, map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ M))
  intro q _ hq
  rw [Finset.mem_range] at hq
  have hlt : n < m * q := by
    have h1 : 1 * q ≤ m * q := Nat.mul_le_mul_right q hm
    omega
  exact coeff_pow_of_X_pow_dvd hs hlt

private lemma one_sub_mul_formalGeom {R : Type*} [CommRing R] {s : PowerSeries R} {m : ℕ}
    (hm : 1 ≤ m) (hs : PowerSeries.X ^ m ∣ s) :
    (1 - s) * formalGeom s = 1 := by
  ext n
  have hmul :
      PowerSeries.coeff n ((1 - s) * formalGeom s) =
        PowerSeries.coeff n ((1 - s) * (Finset.range (n + 1)).sum fun q => s ^ q) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_formalGeom_eq_sum hm hs (by omega : p.2 < n + 1)]
  rw [hmul]
  have htel :
      (1 - s) * ((Finset.range (n + 1)).sum fun q => s ^ q) = 1 - s ^ (n + 1) := by
    have h1 := geom_sum_mul s (n + 1)
    have h2 : (1 - s) * ((Finset.range (n + 1)).sum fun q => s ^ q) =
        -((Finset.range (n + 1)).sum fun q => s ^ q) * (s - 1) := by ring
    rw [h2, neg_mul, h1]
    ring
  rw [htel, map_sub]
  have hzero : PowerSeries.coeff n (s ^ (n + 1)) = 0 := by
    apply coeff_pow_of_X_pow_dvd hs
    have h1 : 1 * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hm
    omega
  rw [hzero, sub_zero]

private noncomputable def modTerm (m j : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.map (Int.castRingHom (ZMod m)) (termSeries j)

private lemma modTerm_eq (m j : ℕ) :
    modTerm m j =
      PowerSeries.X ^ j *
        (Finset.Icc 1 j).prod fun k =>
          ratFac (ZMod m) (k : ZMod m) ((j + 1 : ZMod m) - (k : ZMod m)) := by
  unfold modTerm termSeries
  rw [map_mul, map_pow, PowerSeries.map_X, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hfac : factorSeries j k = ratFac ℤ (k : ℤ) ((j - k + 1 : ℕ) : ℤ) := rfl
  rw [hfac, map_ratFac]
  congr 1
  · simp
  · have hsub : ((j - k + 1 : ℕ) : ℤ) = (j : ℤ) + 1 - (k : ℤ) := by omega
    rw [hsub]
    simp

private noncomputable def blockInit (m a : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.X ^ a *
    (Finset.Icc 1 a).prod fun k =>
      ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))

private noncomputable def blockStep (m a : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.X ^ m *
    (Finset.Icc 1 m).prod fun k =>
      ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))

private lemma prod_Icc_cyclic_shift {M : Type*} [CommMonoid M] (m : ℕ) (f : ZMod m → M)
    (r : ℕ) :
    ((Finset.Icc 1 m).prod fun k => f ((r + k : ℕ) : ZMod m)) =
      (Finset.Icc 1 m).prod fun k => f (k : ZMod m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set s := r % m
  have hs : s < m := Nat.mod_lt r hm
  have hmod :
      ((Finset.Icc 1 m).prod fun k => f ((r + k : ℕ) : ZMod m)) =
        (Finset.Icc 1 m).prod fun k => f ((s + k : ℕ) : ZMod m) := by
    apply Finset.prod_congr rfl
    intro k _
    have hcast : ((r : ℕ) : ZMod m) = ((s : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_mod r m]
    simp [Nat.cast_add, hcast]
  rw [hmod]
  refine Finset.prod_bij (fun k _ => if s + k ≤ m then s + k else s + k - m) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    split_ifs with hle
    · omega
    · omega
  · intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_Icc] at hk1 hk2
    by_cases h1 : s + k1 ≤ m <;> by_cases h2 : s + k2 ≤ m <;> simp [h1, h2] at heq <;> omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    by_cases hsb : s < b
    · refine ⟨b - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hle : s + (b - s) ≤ m := by omega
      simp [hle]
      omega
    · refine ⟨b + m - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hgt : ¬ s + (b + m - s) ≤ m := by omega
      simp [hgt]
      omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs with hle
    · rfl
    · have hadd : s + k - m + m = s + k := by omega
      have hcast : ((s + k : ℕ) : ZMod m) = ((s + k - m : ℕ) : ZMod m) := by
        conv_lhs => rw [← hadd]
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [hcast]

private lemma modTerm_block_eq (m a q : ℕ) :
    modTerm m (a + q * m) = blockInit m a * blockStep m a ^ q := by
  induction q with
  | zero =>
    simp [blockInit, modTerm_eq]
  | succ q ih =>
    have hlen : a + (q + 1) * m = a + q * m + m := by ring
    rw [hlen, modTerm_eq]
    set N := a + q * m
    have hsplit :
        ((Finset.Icc 1 (N + m)).prod fun k =>
          ratFac (ZMod m) (k : ZMod m) (((N + m : ℕ) + 1 : ZMod m) - (k : ZMod m))) =
        ((Finset.Icc 1 N).prod fun k =>
          ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) *
        ((Finset.Icc (N + 1) (N + m)).prod fun k =>
          ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) := by
      have hunion : Finset.Icc 1 (N + m) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + m)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1 hk2
        omega
      have ha : ((N + m : ℕ) : ZMod m) = (a : ZMod m) := by
        simp [N, Nat.cast_add, Nat.cast_mul]
      rw [hunion, Finset.prod_union hdisj, ha]
    have htail :
        ((Finset.Icc (N + 1) (N + m)).prod fun k =>
          ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) =
        (Finset.Icc 1 m).prod fun k =>
          ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m)) := by
      have hshift :
          ((Finset.Icc (N + 1) (N + m)).prod fun k =>
            ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) =
          (Finset.Icc 1 m).prod fun k =>
            ratFac (ZMod m) ((N + k : ℕ) : ZMod m)
              ((a + 1 : ZMod m) - ((N + k : ℕ) : ZMod m)) := by
        refine Finset.prod_bij (fun k _ => k - N) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          omega
        · intro k1 hk1 k2 hk2 h
          rw [Finset.mem_Icc] at hk1 hk2
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨N + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have heq : N + (k - N) = k := by omega
          rw [heq]
      rw [hshift]
      exact prod_Icc_cyclic_shift m
        (fun x => ratFac (ZMod m) x ((a + 1 : ZMod m) - x)) N
    have hN :
        PowerSeries.X ^ N *
          ((Finset.Icc 1 N).prod fun k =>
            ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) =
        modTerm m N := by
      rw [modTerm_eq]
      have ha : ((N : ZMod m) + 1) = (a + 1 : ZMod m) := by
        simp [N, Nat.cast_add, Nat.cast_mul]
      rw [ha]
    rw [hsplit, htail, pow_add]
    calc
      PowerSeries.X ^ N * PowerSeries.X ^ m *
          (((Finset.Icc 1 N).prod fun k =>
              ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) *
            (Finset.Icc 1 m).prod fun k =>
              ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m)))
          = (PowerSeries.X ^ N *
              (Finset.Icc 1 N).prod fun k =>
                ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))) *
            blockStep m a := by unfold blockStep; ring
      _ = modTerm m N * blockStep m a := by rw [hN]
      _ = blockInit m a * blockStep m a ^ q * blockStep m a := by rw [ih]
      _ = blockInit m a * blockStep m a ^ (q + 1) := by rw [pow_succ, mul_assoc]

private lemma coeff_blockDenPoly_zero {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    (blockDenPoly m a).coeff 0 = 1 := by
  unfold blockDenPoly
  rw [Polynomial.coeff_sub]
  have h2 :
      (Polynomial.X ^ m *
        ((Finset.Icc 1 m).prod fun k =>
          Polynomial.C (k : ZMod m) +
            Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X)).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    have hlt : ¬ m ≤ 0 := by omega
    simp [hlt]
  rw [h2, sub_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro k _
  simp

private noncomputable def blockSeries (m a : ℕ) : PowerSeries (ZMod m) :=
  blockInit m a * formalGeom (blockStep m a)

private lemma blockDenPoly_mul_blockSeries {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    (blockDenPoly m a : PowerSeries (ZMod m)) * blockSeries m a =
      (blockNumPoly m a : PowerSeries (ZMod m)) := by
  set D : ℕ → PowerSeries (ZMod m) := fun k =>
    quadDen (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))
  set N : ℕ → PowerSeries (ZMod m) := fun k =>
    linNum (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))
  set F : ℕ → PowerSeries (ZMod m) := fun k =>
    ratFac (ZMod m) (k : ZMod m) ((a + 1 : ZMod m) - (k : ZMod m))
  have hDF : ∀ k : ℕ, D k * F k = N k := fun k => quadDen_mul_ratFac _ _
  have hden :
      (blockDenPoly m a : PowerSeries (ZMod m)) =
        (Finset.Icc 1 m).prod D - PowerSeries.X ^ m * (Finset.Icc 1 m).prod N := by
    unfold blockDenPoly
    simp only [D, N, quadDen, linNum, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, poly_coe_prod, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C]
  have hnum :
      (blockNumPoly m a : PowerSeries (ZMod m)) =
        PowerSeries.X ^ a * (Finset.Icc 1 a).prod N * (Finset.Icc (a + 1) m).prod D := by
    unfold blockNumPoly
    simp only [D, N, quadDen, linNum, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      poly_coe_prod, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C]
  have hstep :
      (Finset.Icc 1 m).prod D * blockStep m a =
        PowerSeries.X ^ m * (Finset.Icc 1 m).prod N := by
    unfold blockStep
    calc
      (Finset.Icc 1 m).prod D * (PowerSeries.X ^ m * (Finset.Icc 1 m).prod F)
          = PowerSeries.X ^ m * ((Finset.Icc 1 m).prod D * (Finset.Icc 1 m).prod F) := by ring
      _ = PowerSeries.X ^ m * (Finset.Icc 1 m).prod (fun k => D k * F k) := by
            rw [Finset.prod_mul_distrib]
      _ = PowerSeries.X ^ m * (Finset.Icc 1 m).prod N := by
            congr 1
            exact Finset.prod_congr rfl (fun k _ => hDF k)
  have hden_eq :
      (blockDenPoly m a : PowerSeries (ZMod m)) =
        (Finset.Icc 1 m).prod D * (1 - blockStep m a) := by
    rw [hden, mul_sub, mul_one, hstep]
  have hdvd : PowerSeries.X ^ m ∣ blockStep m a := dvd_mul_right _ _
  have hinit :
      (Finset.Icc 1 m).prod D * blockInit m a =
        (blockNumPoly m a : PowerSeries (ZMod m)) := by
    have hunion : Finset.Icc 1 m = Finset.Icc 1 a ∪ Finset.Icc (a + 1) m := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) m) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hunion, Finset.prod_union hdisj, hnum]
    unfold blockInit
    calc
      (Finset.Icc 1 a).prod D * (Finset.Icc (a + 1) m).prod D *
          (PowerSeries.X ^ a * (Finset.Icc 1 a).prod F)
          = PowerSeries.X ^ a * ((Finset.Icc 1 a).prod D * (Finset.Icc 1 a).prod F) *
              (Finset.Icc (a + 1) m).prod D := by ring
      _ = PowerSeries.X ^ a * (Finset.Icc 1 a).prod N * (Finset.Icc (a + 1) m).prod D := by
            rw [← Finset.prod_mul_distrib]
            congr 2
            exact Finset.prod_congr rfl (fun k _ => hDF k)
  unfold blockSeries
  calc
    (blockDenPoly m a : PowerSeries (ZMod m)) * (blockInit m a * formalGeom (blockStep m a))
        = (Finset.Icc 1 m).prod D * blockInit m a *
            ((1 - blockStep m a) * formalGeom (blockStep m a)) := by rw [hden_eq]; ring
    _ = (blockNumPoly m a : PowerSeries (ZMod m)) * 1 := by
          rw [hinit, one_sub_mul_formalGeom hm hdvd]
    _ = (blockNumPoly m a : PowerSeries (ZMod m)) := mul_one _

private lemma ogfMod_eq_sum_blockSeries {m : ℕ} (hm : 1 ≤ m) :
    ogfMod m = (Finset.range m).sum (blockSeries m) := by
  ext n
  set Q := n + 1
  have hQ : n < Q * m := by
    have h1 : Q * 1 ≤ Q * m := Nat.mul_le_mul_left Q hm
    omega
  rw [ogfMod, PowerSeries.coeff_map, coeff_ogfA_eq_sum hQ, ← PowerSeries.coeff_map, map_sum,
    map_sum, map_sum]
  change ((Finset.range (Q * m)).sum fun j => PowerSeries.coeff n (modTerm m j)) =
    (Finset.range m).sum fun a => PowerSeries.coeff n (blockSeries m a)
  have hpart :
      ((Finset.range (Q * m)).sum fun j => PowerSeries.coeff n (modTerm m j)) =
        (Finset.range m).sum fun a =>
          (Finset.range Q).sum fun q => PowerSeries.coeff n (modTerm m (a + q * m)) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * m) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      have h1 : (p.2 + 1) * m ≤ Q * m := Nat.mul_le_mul_right m (by omega)
      linarith
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      have hm0 : 0 < m := by omega
      have hmod1 : (p1.1 + p1.2 * m) % m = p1.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1.1]
      have hmod2 : (p2.1 + p2.2 * m) % m = p2.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2.1]
      have ha : p1.1 = p2.1 := by rw [← hmod1, heq, hmod2]
      have hmul : p1.2 * m = p2.2 * m := by omega
      have hq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_right hm0 hmul
      cases p1
      cases p2
      simp only at ha hq
      subst ha
      subst hq
      rfl
    · intro j hj
      rw [Finset.mem_range] at hj
      have hm0 : 0 < m := by omega
      refine ⟨⟨j % m, j / m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        refine ⟨Nat.mod_lt j hm0, ?_⟩
        exact (Nat.div_lt_iff_lt_mul hm0).mpr hj
      · have hdm := Nat.mod_add_div j m
        linarith
    · intro _ _
      rfl
  rw [hpart]
  apply Finset.sum_congr rfl
  intro a _
  unfold blockSeries
  have hgeom :
      PowerSeries.coeff n (blockInit m a * formalGeom (blockStep m a)) =
        PowerSeries.coeff n
          (blockInit m a * (Finset.range Q).sum fun q => blockStep m a ^ q) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hdv : PowerSeries.X ^ m ∣ blockStep m a := dvd_mul_right _ _
    rw [coeff_formalGeom_eq_sum hm hdv (by omega : p.2 < Q)]
  rw [hgeom, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [modTerm_block_eq]

/-- Residue-block rational decomposition: for every integer `m >= 1`, the reduction `ogfMod m` of
`A(x)` modulo `m` equals `sum_{a=0..m-1} blockNumPoly m a / blockDenPoly m a` in `(Z/mZ)[[x]]`,
with each `(blockDenPoly m a).coeff 0 = 1`. -/
theorem ogfMod_eq_sum_blocks {m : ℕ} (hm : 1 ≤ m) :
    ogfMod m =
      (Finset.range m).sum fun a =>
        (blockNumPoly m a : PowerSeries (ZMod m)) *
          Ring.inverse (blockDenPoly m a : PowerSeries (ZMod m)) := by
  rw [ogfMod_eq_sum_blockSeries hm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  have hu : PowerSeries.coeff 0 (blockDenPoly m a : PowerSeries (ZMod m)) = 1 := by
    rw [poly_coe_coeff_zero, coeff_blockDenPoly_zero hm a]
  apply eq_of_mul_left_coeff_zero_one hu
  rw [blockDenPoly_mul_blockSeries hm (by omega : a ≤ m)]
  symm
  calc
    (blockDenPoly m a : PowerSeries (ZMod m)) *
        ((blockNumPoly m a : PowerSeries (ZMod m)) *
          Ring.inverse (blockDenPoly m a : PowerSeries (ZMod m)))
        = (blockNumPoly m a : PowerSeries (ZMod m)) *
            ((blockDenPoly m a : PowerSeries (ZMod m)) *
              Ring.inverse (blockDenPoly m a : PowerSeries (ZMod m))) := by ring
    _ = (blockNumPoly m a : PowerSeries (ZMod m)) * 1 := by
          rw [mul_ringInverse_of_coeff_zero_one hu]
    _ = (blockNumPoly m a : PowerSeries (ZMod m)) := mul_one _

/-- Universal modular rationality: for every integer `m >= 1`, there exist polynomials
`V, U` over `ZMod m` with `V.coeff 0 = 1` such that `V(x) * A(x) = U(x)` in `(Z/mZ)[[x]]`. -/
theorem ogfMod_all_rational {m : ℕ} (hm : 1 ≤ m) :
    ∃ V U : Polynomial (ZMod m),
      V.coeff 0 = 1 ∧
        (V : PowerSeries (ZMod m)) * ogfMod m = (U : PowerSeries (ZMod m)) := by
  refine ⟨(Finset.range m).prod (blockDenPoly m),
    (Finset.range m).sum fun a =>
      blockNumPoly m a * ((Finset.range m).erase a).prod (blockDenPoly m), ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    apply Finset.prod_eq_one
    intro a _
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_blockDenPoly_zero hm a]
  · rw [ogfMod_eq_sum_blockSeries hm, Finset.mul_sum, poly_coe_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.mul_prod_erase (Finset.range m) (blockDenPoly m) ha, Polynomial.coe_mul,
      Polynomial.coe_mul]
    have hba := blockDenPoly_mul_blockSeries hm (le_of_lt (Finset.mem_range.mp ha))
    set Ep : Polynomial (ZMod m) := ((Finset.range m).erase a).prod (blockDenPoly m)
    change (blockDenPoly m a : PowerSeries (ZMod m)) * (Ep : PowerSeries (ZMod m)) *
        blockSeries m a =
      (blockNumPoly m a : PowerSeries (ZMod m)) * (Ep : PowerSeries (ZMod m))
    calc
      (blockDenPoly m a : PowerSeries (ZMod m)) * (Ep : PowerSeries (ZMod m)) * blockSeries m a
          = (blockDenPoly m a : PowerSeries (ZMod m)) * blockSeries m a *
              (Ep : PowerSeries (ZMod m)) := by ring
      _ = (blockNumPoly m a : PowerSeries (ZMod m)) * (Ep : PowerSeries (ZMod m)) := by rw [hba]

/-! ## Section 2: Universal prime rationality, sharp `(2*p - 2)`-recurrence, and exact degree -/

private lemma prod_univ_X_add_C_zmod (p : ℕ) [Fact p.Prime] :
    (Finset.univ.prod fun c : ZMod p => Polynomial.X + Polynomial.C c) =
      (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
  have hsub :
      (Finset.univ.prod fun c : ZMod p => Polynomial.X - Polynomial.C c) =
        (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
    have hdvd :
        (Finset.univ.prod fun c : ZMod p => Polynomial.X - Polynomial.C c) ∣
          (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
      apply Finset.prod_dvd_of_coprime
      · intro a _ b _ hab
        exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
      · intro c _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, ZMod.pow_card, sub_self]
    rcases hdvd with ⟨Q, hQ⟩
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hmonL :
        (Finset.univ.prod fun c : ZMod p => Polynomial.X - Polynomial.C c).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)
    have hdegL :
        (Finset.univ.prod fun c : ZMod p => Polynomial.X - Polynomial.C c).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)]
      simp [ZMod.card p]
    have hdegR : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        exact hp
    have hmonR : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).Monic := by
      apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p)
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast hp
    have hQne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero] at hQ
      exact hmonR.ne_zero hQ
    have hdegQ : Q.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul hmonL.ne_zero hQne
      rw [← hQ, hdegR, hdegL] at hadd
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegQ] at hQ
    have hlead := congrArg Polynomial.leadingCoeff hQ
    rw [hmonR.leadingCoeff, Polynomial.leadingCoeff_mul, hmonL.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlead
    rw [hQ, ← hlead, Polynomial.C_1, mul_one]
  rw [← hsub]
  refine Finset.prod_bij (fun c _ => -c) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a _ b _ h
    exact neg_injective h
  · intro b _
    exact ⟨-b, Finset.mem_univ _, neg_neg b⟩
  · intro c _
    simp [sub_eq_add_neg]

private lemma fermat_linear_prod_zmod (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (u v : A) :
    (Finset.univ.prod fun c : ZMod p => u + algebraMap (ZMod p) A c * v) =
      u ^ p - u * v ^ (p - 1) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set P := Polynomial (ZMod p)
  set PP := Polynomial P
  have hbiv :
      (Finset.univ.prod fun c : ZMod p =>
        (Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)) =
      (Polynomial.X : PP) ^ p -
        Polynomial.C ((Polynomial.X : P) ^ (p - 1)) * Polynomial.X := by
    set L : PP := Finset.univ.prod fun c : ZMod p =>
      (Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)
    set R : PP := (Polynomial.X : PP) ^ p -
      Polynomial.C ((Polynomial.X : P) ^ (p - 1)) * Polynomial.X
    have heval : ∀ α : ZMod p,
        Polynomial.map (Polynomial.evalRingHom α) L =
          Polynomial.map (Polynomial.evalRingHom α) R := by
      intro α
      dsimp only [L, R]
      rw [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C]
      have hfac_map : ∀ c : ZMod p,
          Polynomial.map (Polynomial.evalRingHom α)
            ((Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)) =
          Polynomial.X + Polynomial.C (c * α) := by
        intro c
        rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      simp only [hfac_map, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases hα : α = 0
      · subst hα
        have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by omega)
        simp [h0]
      · have hbij :
            (Finset.univ.prod fun c : ZMod p => Polynomial.X + Polynomial.C (c * α)) =
              (Finset.univ.prod fun c : ZMod p => Polynomial.X + Polynomial.C c) := by
          refine Finset.prod_bij (fun c _ => c * α) ?_ ?_ ?_ ?_
          · intro _ _
            exact Finset.mem_univ _
          · intro a _ b _ h
            exact mul_right_cancel₀ hα h
          · intro b _
            exact ⟨b * α⁻¹, Finset.mem_univ _, by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]⟩
          · intro _ _
            rfl
        rw [hbij, prod_univ_X_add_C_zmod p, ZMod.pow_card_sub_one_eq_one hα, Polynomial.C_1,
          one_mul]
    have hLfac :
        L = Polynomial.X *
          ((Finset.univ.erase (0 : ZMod p)).prod fun c : ZMod p =>
            (Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)) := by
      have h := (Finset.mul_prod_erase Finset.univ
        (fun c : ZMod p => (Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X))
        (Finset.mem_univ (0 : ZMod p))).symm
      simpa [L] using h
    have hdeg_prod : ∀ (S : Finset (ZMod p)) (j : ℕ),
        ((S.prod fun c : ZMod p =>
          (Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)).coeff j).natDegree ≤
          S.card := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro j
        by_cases hj : j = 0
        · subst hj
          simp
        · rw [Finset.prod_empty, Polynomial.coeff_one, if_neg hj, Polynomial.natDegree_zero]
          exact Nat.zero_le _
      · intro a S haS ih j
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS]
        set G := S.prod fun c : ZMod p =>
          (Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)
        have hstep :
            (((Polynomial.X : PP) + Polynomial.C (Polynomial.C a * Polynomial.X)) * G).coeff j =
              (if j = 0 then 0 else G.coeff (j - 1)) +
                Polynomial.C a * Polynomial.X * G.coeff j := by
          rw [add_mul, Polynomial.coeff_add, poly_coeff_X_mul, Polynomial.coeff_C_mul]
        rw [hstep]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · split_ifs
          · simp
          · exact (ih (j - 1)).trans (Nat.le_succ _)
        · by_cases h0 : Polynomial.C a * (Polynomial.X : P) * G.coeff j = 0
          · simp [h0]
          · have ha0 : Polynomial.C a * (Polynomial.X : P) ≠ 0 := left_ne_zero_of_mul h0
            have hg0 : G.coeff j ≠ 0 := right_ne_zero_of_mul h0
            rw [Polynomial.natDegree_mul ha0 hg0]
            have h1 : (Polynomial.C a * (Polynomial.X : P)).natDegree ≤ 1 := by
              exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)
            have h2 := ih j
            omega
    ext j
    have hdiff_eval : ∀ α : ZMod p, ((L - R).coeff j).eval α = 0 := by
      intro α
      have h := congrArg (fun q => Polynomial.coeff q j) (heval α)
      simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h
      rw [Polynomial.coeff_sub, Polynomial.eval_sub, h, sub_self]
    have hsub_zero : (L - R).coeff j = 0 := by
      by_cases hj : j = 0
      · subst hj
        rw [Polynomial.coeff_sub, hLfac, poly_coeff_X_mul, if_pos rfl]
        dsimp only [R]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega),
          Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, sub_zero, sub_self]
      · have hdegL : (L.coeff j).natDegree ≤ p - 1 := by
          rw [hLfac, poly_coeff_X_mul, if_neg hj]
          have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
          exact (hdeg_prod _ (j - 1)).trans (le_of_eq hcard)
        have hdegR : (R.coeff j).natDegree ≤ p - 1 := by
          dsimp only [R]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X]
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · split_ifs <;> simp
          · split_ifs <;> simp
        have hdegD : ((L - R).coeff j).natDegree < p := by
          rw [Polynomial.coeff_sub]
          have hle : (L.coeff j - R.coeff j).natDegree ≤ p - 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hdegL hdegR)
          omega
        by_contra hne
        have hroots : p ≤ ((L - R).coeff j).roots.card := by
          have hsub_fin : (Finset.univ : Finset (ZMod p)).val ⊆ ((L - R).coeff j).roots := by
            rw [Multiset.subset_iff]
            intro α _
            rw [Polynomial.mem_roots hne]
            exact hdiff_eval α
          have hle := Multiset.card_le_card (Multiset.dedup_le ((L - R).coeff j).roots)
          let rfin : Finset (ZMod p) :=
            ⟨((L - R).coeff j).roots.dedup, Multiset.nodup_dedup _⟩
          have hle2 : (Finset.univ : Finset (ZMod p)).card ≤ rfin.card := by
            apply Finset.card_le_card
            intro α _
            exact Multiset.mem_dedup.mpr (hsub_fin (Finset.mem_univ α))
          change (Finset.univ : Finset (ZMod p)).card ≤
            ((L - R).coeff j).roots.dedup.card at hle2
          have hcard : (Finset.univ : Finset (ZMod p)).card = p := by simp [ZMod.card p]
          omega
        have hlt := Polynomial.card_roots' ((L - R).coeff j)
        omega
    rw [Polynomial.coeff_sub] at hsub_zero
    exact congrArg (fun f => Polynomial.coeff f _) (sub_eq_zero.mp hsub_zero)
  let φ : P →+* A := Polynomial.eval₂RingHom (algebraMap (ZMod p) A) v
  let ψ : PP →+* A := Polynomial.eval₂RingHom φ u
  have happ := congrArg ψ hbiv
  have hφX : φ Polynomial.X = v := Polynomial.eval₂_X (algebraMap (ZMod p) A) v
  have hφC : ∀ c : ZMod p, φ (Polynomial.C c) = algebraMap (ZMod p) A c :=
    fun _ => Polynomial.eval₂_C (algebraMap (ZMod p) A) v
  have hψX : ψ Polynomial.X = u := Polynomial.eval₂_X φ u
  have hψC : ∀ q : P, ψ (Polynomial.C q) = φ q := fun _ => Polynomial.eval₂_C φ u
  rw [map_prod, map_sub, map_pow, map_mul, hψX, hψC] at happ
  have hterm : ∀ c : ZMod p,
      ψ ((Polynomial.X : PP) + Polynomial.C (Polynomial.C c * Polynomial.X)) =
        u + algebraMap (ZMod p) A c * v := by
    intro c
    rw [map_add, hψX, hψC, map_mul, hφC, hφX]
  have hpow : φ ((Polynomial.X : P) ^ (p - 1)) = v ^ (p - 1) := by
    rw [map_pow, hφX]
  simp only [hterm, hpow] at happ
  rw [happ]
  ring

private lemma one_sub_X_pow_pred_zmod (p : ℕ) [Fact p.Prime] :
    (1 - (Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) =
      (Finset.range p).sum fun i => Polynomial.X ^ i := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hne : (1 - (Polynomial.X : Polynomial (ZMod p))) ≠ 0 := by
    intro h
    have hc := congrArg (fun q => Polynomial.coeff q 0) h
    simp at hc
  apply mul_left_cancel₀ hne
  rw [← pow_succ', Nat.sub_add_cancel hp, sub_pow_char, one_pow]
  have hgeom := geom_sum_mul (Polynomial.X : Polynomial (ZMod p)) p
  have hrhs :
      (1 - (Polynomial.X : Polynomial (ZMod p))) *
        ((Finset.range p).sum fun i => Polynomial.X ^ i) =
      -((Finset.range p).sum fun i => (Polynomial.X : Polynomial (ZMod p)) ^ i) *
        (Polynomial.X - 1) := by ring
  rw [hrhs, neg_mul, hgeom]
  ring

private lemma prod_Icc_one_eq_prod_univ_zmod {M : Type*} [CommMonoid M] {m : ℕ} [NeZero m]
    (f : ZMod m → M) :
    ((Finset.Icc 1 m).prod fun k => f (k : ZMod m)) = Finset.univ.prod f := by
  have hm : 0 < m := NeZero.pos m
  refine Finset.prod_bij (fun k _ => (k : ZMod m)) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_Icc] at hk1 hk2
    have h1 : k1 % m = if k1 = m then 0 else k1 := by
      split_ifs with h
      · rw [h]
        exact Nat.mod_self m
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : k2 % m = if k2 = m then 0 else k2 := by
      split_ifs with h
      · rw [h]
        exact Nat.mod_self m
      · exact Nat.mod_eq_of_lt (by omega)
    have hmod : k1 % m = k2 % m := by
      have hv := congrArg ZMod.val heq
      simpa [ZMod.val_natCast] using hv
    rw [h1, h2] at hmod
    by_cases e1 : k1 = m <;> by_cases e2 : k2 = m <;> simp [e1, e2] at hmod <;> omega
  · intro c _
    by_cases hc : c = 0
    · subst hc
      exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ZMod.natCast_self m⟩
    · have hvpos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc ((ZMod.val_eq_zero c).mp h))
      have hvlt : c.val < m := c.val_lt
      exact ⟨c.val, Finset.mem_Icc.mpr ⟨hvpos, le_of_lt hvlt⟩, ZMod.natCast_zmod_val c⟩
  · intro _ _
    rfl

/-- Fermat denominator collapse: for every prime `p` and every `a : Nat`, the residue-class
denominator `blockDenPoly p a` is independent of `a` and equals
`primeDenPoly p = 1 - sum_{j=p-1..2*p-2} x^j` in `(ZMod p)[x]`. -/
theorem blockDenPoly_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    blockDenPoly p a = primeDenPoly p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  unfold blockDenPoly primeDenPoly
  set s : ZMod p := (a + 1 : ZMod p)
  have hD1 :
      ((Finset.Icc 1 p).prod fun k =>
        1 + Polynomial.C (k : ZMod p) * Polynomial.X +
          Polynomial.C (s - (k : ZMod p)) * Polynomial.X ^ 2) =
      (1 + Polynomial.C s * Polynomial.X ^ 2) ^ p -
        (1 + Polynomial.C s * Polynomial.X ^ 2) *
          (Polynomial.X * (1 - Polynomial.X)) ^ (p - 1) := by
    rw [prod_Icc_one_eq_prod_univ_zmod (fun c : ZMod p =>
      1 + Polynomial.C c * Polynomial.X + Polynomial.C (s - c) * Polynomial.X ^ 2)]
    have hrw :
        (Finset.univ.prod fun c : ZMod p =>
          1 + Polynomial.C c * Polynomial.X + Polynomial.C (s - c) * Polynomial.X ^ 2) =
        (Finset.univ.prod fun c : ZMod p =>
          (1 + Polynomial.C s * Polynomial.X ^ 2) +
            algebraMap (ZMod p) (Polynomial (ZMod p)) c * (Polynomial.X * (1 - Polynomial.X))) := by
      apply Finset.prod_congr rfl
      intro c _
      rw [Polynomial.algebraMap_eq, map_sub]
      ring
    rw [hrw]
    exact fermat_linear_prod_zmod p (1 + Polynomial.C s * Polynomial.X ^ 2)
      (Polynomial.X * (1 - Polynomial.X))
  have hD2 :
      ((Finset.Icc 1 p).prod fun k =>
        Polynomial.C (k : ZMod p) + Polynomial.C (s - (k : ZMod p)) * Polynomial.X) =
      (Polynomial.C s * Polynomial.X) ^ p -
        (Polynomial.C s * Polynomial.X) * (1 - Polynomial.X) ^ (p - 1) := by
    rw [prod_Icc_one_eq_prod_univ_zmod
      (fun c : ZMod p => Polynomial.C c + Polynomial.C (s - c) * Polynomial.X)]
    have hrw :
        (Finset.univ.prod fun c : ZMod p =>
          Polynomial.C c + Polynomial.C (s - c) * Polynomial.X) =
        (Finset.univ.prod fun c : ZMod p =>
          Polynomial.C s * Polynomial.X +
            algebraMap (ZMod p) (Polynomial (ZMod p)) c * (1 - Polynomial.X)) := by
      apply Finset.prod_congr rfl
      intro c _
      rw [Polynomial.algebraMap_eq, map_sub]
      ring
    rw [hrw]
    exact fermat_linear_prod_zmod p (Polynomial.C s * Polynomial.X) (1 - Polynomial.X)
  rw [hD1, hD2]
  have hpow1 :
      (1 + Polynomial.C s * (Polynomial.X : Polynomial (ZMod p)) ^ 2) ^ p =
        1 + Polynomial.C s * Polynomial.X ^ (2 * p) := by
    rw [add_pow_char, one_pow, mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul]
  have hpow2 :
      (Polynomial.C s * (Polynomial.X : Polynomial (ZMod p))) ^ p =
        Polynomial.C s * Polynomial.X ^ p := by
    rw [mul_pow, ← Polynomial.C_pow, ZMod.pow_card]
  have hcancel :
      1 + Polynomial.C s * (Polynomial.X : Polynomial (ZMod p)) ^ (2 * p) -
          (1 + Polynomial.C s * Polynomial.X ^ 2) *
            (Polynomial.X * (1 - Polynomial.X)) ^ (p - 1) -
        Polynomial.X ^ p *
          (Polynomial.C s * Polynomial.X ^ p -
            Polynomial.C s * Polynomial.X * (1 - Polynomial.X) ^ (p - 1)) =
      1 - Polynomial.X ^ (p - 1) * (1 - Polynomial.X) ^ (p - 1) := by
    rw [mul_pow]
    have hx2p : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ p =
        Polynomial.X ^ (2 * p) := by rw [← pow_add, two_mul]
    have hxp1 : (Polynomial.X : Polynomial (ZMod p)) ^ 2 * Polynomial.X ^ (p - 1) =
        Polynomial.X ^ p * Polynomial.X := by
      rw [← pow_add, ← pow_succ]
      congr 1
      have := hp.one_le
      omega
    linear_combination
      (Polynomial.C s * (1 - (Polynomial.X : Polynomial (ZMod p))) ^ (p - 1)) * (-hxp1) +
        Polynomial.C s * hx2p
  rw [hpow1, hpow2, hcancel, one_sub_X_pow_pred_zmod p, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun i _ => p - 1 + i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    have := hp.one_le
    omega
  · intro i1 _ i2 _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - (p - 1), Finset.mem_range.mpr ?_, by omega⟩
    have := hp.one_le
    omega
  · intro i _
    rw [pow_add]

/-- Universal prime rationality: for every prime `p`,
`(1 - sum_{j=p-1..2*p-2} x^j) * A(x) = primeNumPoly p` in `(ZMod p)[[x]]`. -/
theorem ogfMod_prime_rational {p : ℕ} (hp : p.Prime) :
    (primeDenPoly p : PowerSeries (ZMod p)) * ogfMod p =
      (primeNumPoly p : PowerSeries (ZMod p)) := by
  rw [ogfMod_eq_sum_blockSeries hp.one_le, Finset.mul_sum, primeNumPoly, poly_coe_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [← blockDenPoly_prime hp a]
  exact blockDenPoly_mul_blockSeries hp.one_le (le_of_lt ha)

private lemma sum_univ_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2) :
    (Finset.univ : Finset (ZMod p)).sum (fun c => c) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have hneg :
      (Finset.univ : Finset (ZMod p)).sum (fun c => c) =
        (Finset.univ : Finset (ZMod p)).sum (fun c => -c) := by
    refine Finset.sum_bij (fun c _ => -c) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a _ b _ h
      exact neg_injective h
    · intro b _
      exact ⟨-b, Finset.mem_univ _, neg_neg b⟩
    · intro c _
      simp
  have hadd : (2 : ZMod p) * (Finset.univ : Finset (ZMod p)).sum (fun c => c) = 0 := by
    rw [two_mul]
    nth_rw 2 [hneg]
    rw [Finset.sum_neg_distrib, add_neg_cancel]
  exact (mul_eq_zero.mp hadd).resolve_left h2

private lemma sum_univ_zmod_inv_eq_zero {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2) :
    (Finset.univ : Finset (ZMod p)).sum (fun c => c⁻¹) = 0 := by
  rw [← sum_univ_zmod_eq_zero hp hp2]
  refine Finset.sum_bij (fun c _ => c⁻¹) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a _ b _ h
    exact inv_injective h
  · intro b _
    exact ⟨b⁻¹, Finset.mem_univ _, inv_inv b⟩
  · intro _ _
    rfl

private lemma sum_univ_zmod_cube_eq_zero {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2) :
    (Finset.univ : Finset (ZMod p)).sum (fun c => c ^ 3) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have hneg :
      (Finset.univ : Finset (ZMod p)).sum (fun c => c ^ 3) =
        (Finset.univ : Finset (ZMod p)).sum (fun c => -(c ^ 3)) := by
    refine Finset.sum_bij (fun c _ => -c) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a _ b _ h
      exact neg_injective h
    · intro b _
      exact ⟨-b, Finset.mem_univ _, neg_neg b⟩
    · intro c _
      ring
  have hadd : (2 : ZMod p) * (Finset.univ : Finset (ZMod p)).sum (fun c => c ^ 3) = 0 := by
    rw [two_mul]
    nth_rw 2 [hneg]
    rw [Finset.sum_neg_distrib, add_neg_cancel]
  exact (mul_eq_zero.mp hadd).resolve_left h2

private lemma prod_nonzero_zmod_eq_neg_one {p : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (p - 1)).prod fun j => (j : ZMod p)) = -1 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hfac : ∀ n : ℕ, ((Finset.Icc 1 n).prod fun j => j) = n.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]
  have hcast :
      ((Finset.Icc 1 (p - 1)).prod fun j => (j : ZMod p)) = ((p - 1).factorial : ZMod p) := by
    rw [← hfac (p - 1), Nat.cast_prod]
  rw [hcast, ZMod.wilsons_lemma p]

private lemma prod_quad_top_three {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι)
    (α β : ι → R) :
    (∀ m : ℕ, 2 * S.card < m →
      ((S.prod fun i => Polynomial.C (β i) + Polynomial.C (α i) * Polynomial.X +
        Polynomial.X ^ 2)).coeff m = 0) ∧
    ((S.prod fun i => Polynomial.C (β i) + Polynomial.C (α i) * Polynomial.X +
        Polynomial.X ^ 2)).coeff (2 * S.card) = 1 ∧
    (1 ≤ S.card →
      ((S.prod fun i => Polynomial.C (β i) + Polynomial.C (α i) * Polynomial.X +
        Polynomial.X ^ 2)).coeff (2 * S.card - 1) = S.sum α) ∧
    (2 ≤ S.card →
      (2 : R) * ((S.prod fun i => Polynomial.C (β i) + Polynomial.C (α i) * Polynomial.X +
        Polynomial.X ^ 2)).coeff (2 * S.card - 2) =
        (S.sum α) ^ 2 - (S.sum fun i => α i ^ 2) + (2 : R) * S.sum β) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · refine ⟨?_, by simp, by simp, by simp⟩
    intro m hm
    rw [Finset.card_empty, mul_zero] at hm
    rw [Finset.prod_empty, Polynomial.coeff_one, if_neg (by omega)]
  · intro a T haT ih
    rcases ih with ⟨ih_gt, ih_0, ih_1, ih_2⟩
    set G : Polynomial R := T.prod fun i =>
      Polynomial.C (β i) + Polynomial.C (α i) * Polynomial.X + Polynomial.X ^ 2
    set F : Polynomial R :=
      Polynomial.C (β a) + Polynomial.C (α a) * Polynomial.X + Polynomial.X ^ 2
    have hcoeff : ∀ m : ℕ, (F * G).coeff m =
        β a * G.coeff m + α a * (if m = 0 then 0 else G.coeff (m - 1)) +
          (if m < 2 then 0 else G.coeff (m - 2)) := by
      intro m
      simp only [F, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        poly_coeff_X_mul, Polynomial.coeff_X_pow_mul']
      congr 1
      by_cases hm2 : 2 ≤ m
      · rw [if_pos hm2, if_neg (by omega)]
      · rw [if_neg hm2, if_pos (by omega)]
    rw [Finset.prod_insert haT, Finset.card_insert_of_notMem haT]
    set k := T.card
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      rw [hcoeff m, ih_gt m (by omega), mul_zero, zero_add, if_neg (by omega),
        ih_gt (m - 1) (by omega), mul_zero, zero_add, if_neg (by omega),
        ih_gt (m - 2) (by omega)]
    · rw [hcoeff (2 * (k + 1)), ih_gt (2 * (k + 1)) (by omega), if_neg (by omega),
        ih_gt (2 * (k + 1) - 1) (by omega), if_neg (by omega)]
      have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
      rw [hsub, ih_0]
      ring
    · intro _
      rw [Finset.sum_insert haT, hcoeff (2 * (k + 1) - 1),
        ih_gt (2 * (k + 1) - 1) (by omega), if_neg (by omega)]
      have h1 : 2 * (k + 1) - 1 - 1 = 2 * k := by omega
      rw [h1, ih_0]
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hT : T = ∅ := Finset.card_eq_zero.mp hk0
        subst hT
        simp [k]
      · rw [if_neg (by omega)]
        have h2 : 2 * (k + 1) - 1 - 2 = 2 * k - 1 := by omega
        rw [h2, ih_1 hkpos]
        ring
    · intro hk2
      rw [Finset.sum_insert haT, Finset.sum_insert haT, Finset.sum_insert haT,
        hcoeff (2 * (k + 1) - 2)]
      have hm0 : 2 * (k + 1) - 2 = 2 * k := by omega
      rw [hm0, ih_0, if_neg (by omega), ih_1 (by omega)]
      by_cases hk1 : k = 1
      · have hcard1 : T.card = 1 := hk1
        rcases Finset.card_eq_one.mp hcard1 with ⟨b, rfl⟩
        simp only [k, Finset.card_singleton, mul_one, lt_self_iff_false, ↓reduceIte,
          Nat.sub_self, Finset.sum_singleton]
        dsimp only [G]
        rw [Finset.prod_singleton]
        have hGb0 : (Polynomial.C (β b) + Polynomial.C (α b) * Polynomial.X +
            Polynomial.X ^ 2).coeff 0 = β b := by
          simp
        rw [hGb0]
        ring
      · have hge2 : 2 ≤ k := by omega
        rw [if_neg (by omega)]
        have h2 := ih_2 hge2
        linear_combination h2

private lemma blockNumPoly_odd_prime_top {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∀ m : ℕ, 2 * p - 2 ≤ m → (primeNumPoly p).coeff m = 0) ∧
      (primeNumPoly p).coeff (2 * p - 3) = (((p + 1) / 2 : ℕ) : ZMod p) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsum1 : ((Finset.Icc 1 (p - 1)).sum fun j => (j : ZMod p)) = 0 := by
    have h := sum_univ_zmod_eq_zero hp hp2
    have hsplit :
        ((Finset.Icc 1 p).sum fun j => (j : ZMod p)) =
          ((Finset.Icc 1 (p - 1)).sum fun j => (j : ZMod p)) + (p : ZMod p) := by
      have hsub := Finset.sum_Icc_succ_top (a := 1) (b := p - 1) (by omega : 1 ≤ p - 1 + 1)
        (fun j : ℕ => (j : ZMod p))
      have hp1 : p - 1 + 1 = p := by omega
      simpa only [hp1] using hsub
    have huniv : ((Finset.Icc 1 p).sum fun j => (j : ZMod p)) =
        (Finset.univ : Finset (ZMod p)).sum (fun c => c) := by
      have hm := prod_Icc_one_eq_prod_univ_zmod (m := p)
        (fun c : ZMod p => Multiplicative.ofAdd c)
      simpa using congrArg Multiplicative.toAdd hm
    rw [ZMod.natCast_self, add_zero] at hsplit
    rw [← hsplit, huniv, h]
  have hsuminv : ((Finset.Icc 1 (p - 1)).sum fun j => (j : ZMod p)⁻¹) = 0 := by
    have h := sum_univ_zmod_inv_eq_zero hp hp2
    have hsplit :
        ((Finset.Icc 1 p).sum fun j => (j : ZMod p)⁻¹) =
          ((Finset.Icc 1 (p - 1)).sum fun j => (j : ZMod p)⁻¹) + (p : ZMod p)⁻¹ := by
      have hsub := Finset.sum_Icc_succ_top (a := 1) (b := p - 1) (by omega : 1 ≤ p - 1 + 1)
        (fun j : ℕ => (j : ZMod p)⁻¹)
      have hp1 : p - 1 + 1 = p := by omega
      simpa only [hp1] using hsub
    have huniv : ((Finset.Icc 1 p).sum fun j => (j : ZMod p)⁻¹) =
        (Finset.univ : Finset (ZMod p)).sum (fun c => c⁻¹) := by
      have hm := prod_Icc_one_eq_prod_univ_zmod (m := p)
        (fun c : ZMod p => Multiplicative.ofAdd c⁻¹)
      simpa using congrArg Multiplicative.toAdd hm
    rw [ZMod.natCast_self, inv_zero, add_zero] at hsplit
    rw [← hsplit, huniv, h]
  have hsum3 : ((Finset.Icc 1 (p - 1)).sum fun j => (j : ZMod p) ^ 3) = 0 := by
    have h := sum_univ_zmod_cube_eq_zero hp hp2
    have hsplit :
        ((Finset.Icc 1 p).sum fun j => (j : ZMod p) ^ 3) =
          ((Finset.Icc 1 (p - 1)).sum fun j => (j : ZMod p) ^ 3) + (p : ZMod p) ^ 3 := by
      have hsub := Finset.sum_Icc_succ_top (a := 1) (b := p - 1) (by omega : 1 ≤ p - 1 + 1)
        (fun j : ℕ => (j : ZMod p) ^ 3)
      have hp1 : p - 1 + 1 = p := by omega
      simpa only [hp1] using hsub
    have huniv : ((Finset.Icc 1 p).sum fun j => (j : ZMod p) ^ 3) =
        (Finset.univ : Finset (ZMod p)).sum (fun c => c ^ 3) := by
      have hm := prod_Icc_one_eq_prod_univ_zmod (m := p)
        (fun c : ZMod p => Multiplicative.ofAdd (c ^ 3))
      simpa using congrArg Multiplicative.toAdd hm
    rw [ZMod.natCast_self] at hsplit
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsplit
    rw [← hsplit, huniv, h]
  set H2 : ZMod p := (Finset.Icc 1 (p - 1)).sum fun j => ((j : ZMod p)⁻¹) ^ 2
  have hlast : blockNumPoly p (p - 1) =
      -(Finset.Icc (p - 1) (2 * p - 2)).sum fun j => Polynomial.X ^ j := by
    unfold blockNumPoly
    have htail : Finset.Icc (p - 1 + 1) p = {p} := by
      have hp1 : p - 1 + 1 = p := by omega
      rw [hp1, Finset.Icc_self]
    have hps : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have hp1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hp1, show p - 1 + 1 = p by omega, ZMod.natCast_self]
    rw [htail, Finset.prod_singleton]
    simp only [hps, zero_sub, ZMod.natCast_self, map_zero, zero_mul, add_zero, neg_zero, mul_one]
    have hlin :
        ((Finset.Icc 1 (p - 1)).prod fun k =>
          Polynomial.C (k : ZMod p) + Polynomial.C (-(k : ZMod p)) * Polynomial.X) =
        Polynomial.C ((Finset.Icc 1 (p - 1)).prod fun k => (k : ZMod p)) *
          (1 - Polynomial.X) ^ (p - 1) := by
      have hrw :
          ((Finset.Icc 1 (p - 1)).prod fun k =>
            Polynomial.C (k : ZMod p) + Polynomial.C (-(k : ZMod p)) * Polynomial.X) =
          (Finset.Icc 1 (p - 1)).prod fun k =>
            Polynomial.C (k : ZMod p) * (1 - Polynomial.X) := by
        apply Finset.prod_congr rfl
        intro k _
        rw [map_neg]
        ring
      rw [hrw, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Nat.card_Icc]
      have hc : p - 1 + 1 - 1 = p - 1 := by omega
      rw [hc]
    rw [hlin, prod_nonzero_zmod_eq_neg_one hp, map_neg, map_one, one_sub_X_pow_pred_zmod p]
    have hmul :
        (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) *
          (-1 * (Finset.range p).sum fun i => Polynomial.X ^ i) =
        -(Finset.range p).sum fun i => Polynomial.X ^ (p - 1 + i) := by
      rw [neg_one_mul, mul_neg, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [hmul]
    congr 1
    refine Finset.sum_bij (fun i _ => p - 1 + i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i1 _ i2 _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - (p - 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  have hmid : ∀ s ∈ Finset.Icc 1 (p - 1),
      (∀ m : ℕ, 2 * p ≤ m → (blockNumPoly p (s - 1)).coeff m = 0) ∧
      (blockNumPoly p (s - 1)).coeff (2 * p - 1) = -(s : ZMod p) ∧
      (blockNumPoly p (s - 1)).coeff (2 * p - 2) = -(s : ZMod p) - 1 ∧
      (2 : ZMod p) * (blockNumPoly p (s - 1)).coeff (2 * p - 3) =
        -(2 : ZMod p) * (s : ZMod p) + H2 * (s : ZMod p) ^ 3 - 2 -
          (2 : ZMod p) * (s : ZMod p) *
            ((Finset.Icc s (p - 1)).sum fun j => (j : ZMod p)⁻¹) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hsne : (s : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp h
      have hle : p ≤ s := Nat.le_of_dvd (by omega) hdvd
      omega
    have hjne : ∀ j ∈ Finset.Icc 1 (p - 1), (j : ZMod p) ≠ 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      intro h
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
      have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd
      omega
    set α : ℕ → ZMod p := fun j => (s : ZMod p) * (j : ZMod p)⁻¹ - 1
    set β : ℕ → ZMod p := fun j => if s ≤ j then (j : ZMod p)⁻¹ else 0
    set Q : Polynomial (ZMod p) :=
      (Finset.Icc 1 (p - 1)).prod fun j =>
        Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2
    have hdirect :
        blockNumPoly p (s - 1) =
          Polynomial.C (-(s : ZMod p)) *
            (Polynomial.C ((s : ZMod p)⁻¹) + Polynomial.X) * Q := by
      unfold blockNumPoly
      have hs1 : ((s - 1 : ℕ) : ZMod p) + 1 = (s : ZMod p) := by
        have h : ((s - 1 : ℕ) : ZMod p) + 1 = ((s - 1 + 1 : ℕ) : ZMod p) := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [h, show s - 1 + 1 = s by omega]
      have hsub1 : s - 1 + 1 = s := by omega
      rw [hs1, hsub1]
      have hsplit_hi :
          ((Finset.Icc s p).prod fun k =>
            1 + Polynomial.C (k : ZMod p) * Polynomial.X +
              Polynomial.C ((s : ZMod p) - (k : ZMod p)) * Polynomial.X ^ 2) =
          (1 + Polynomial.C (s : ZMod p) * Polynomial.X) *
            ((Finset.Icc (s + 1) p).prod fun k =>
              1 + Polynomial.C (k : ZMod p) * Polynomial.X +
                Polynomial.C ((s : ZMod p) - (k : ZMod p)) * Polynomial.X ^ 2) := by
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : s ≤ p),
          Finset.prod_insert (by simp)]
        simp
      rw [hsplit_hi]
      have hlo :
          Polynomial.X ^ (s - 1) *
            ((Finset.Icc 1 (s - 1)).prod fun k =>
              Polynomial.C (k : ZMod p) +
                Polynomial.C ((s : ZMod p) - (k : ZMod p)) * Polynomial.X) =
          Polynomial.C ((Finset.Icc 1 (s - 1)).prod fun j => (j : ZMod p)) *
            ((Finset.Icc 1 (s - 1)).prod fun j =>
              Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2) := by
        have hreidx :
            ((Finset.Icc 1 (s - 1)).prod fun k =>
              Polynomial.C (k : ZMod p) +
                Polynomial.C ((s : ZMod p) - (k : ZMod p)) * Polynomial.X) =
            (Finset.Icc 1 (s - 1)).prod fun j =>
              Polynomial.C ((s : ZMod p) - (j : ZMod p)) +
                Polynomial.C (j : ZMod p) * Polynomial.X := by
          refine Finset.prod_bij (fun k _ => s - k) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_Icc] at hk ⊢
            omega
          · intro k1 hk1 k2 hk2 h
            rw [Finset.mem_Icc] at hk1 hk2
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            exact ⟨s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have hc : ((s - k : ℕ) : ZMod p) = (s : ZMod p) - (k : ZMod p) := by
              rw [Nat.cast_sub (by omega)]
            simp [hc]
        rw [hreidx]
        have hcard : (Finset.Icc 1 (s - 1)).card = s - 1 := by
          rw [Nat.card_Icc]
          omega
        have hxpow : (Polynomial.X : Polynomial (ZMod p)) ^ (s - 1) =
            (Finset.Icc 1 (s - 1)).prod fun _ => Polynomial.X := by
          rw [Finset.prod_const, hcard]
        rw [hxpow, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j hj
        have hj0 : (j : ZMod p) ≠ 0 := hjne j
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
            have := (Finset.mem_Icc.mp hj).2; omega⟩)
        have hns : ¬ s ≤ j := by
          have := (Finset.mem_Icc.mp hj).2
          omega
        simp only [β, if_neg hns, α, map_zero, zero_add, map_sub, map_mul, map_one]
        have hmul : Polynomial.C (j : ZMod p) * Polynomial.C ((j : ZMod p)⁻¹) = 1 := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hj0, Polynomial.C_1]
        linear_combination -Polynomial.C (s : ZMod p) * Polynomial.X * hmul
      have hhi :
          ((Finset.Icc (s + 1) p).prod fun k =>
            1 + Polynomial.C (k : ZMod p) * Polynomial.X +
              Polynomial.C ((s : ZMod p) - (k : ZMod p)) * Polynomial.X ^ 2) =
          Polynomial.C ((Finset.Icc s (p - 1)).prod fun j => (j : ZMod p)) *
            ((Finset.Icc s (p - 1)).prod fun j =>
              Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2) := by
        have hreidx :
            ((Finset.Icc (s + 1) p).prod fun k =>
              1 + Polynomial.C (k : ZMod p) * Polynomial.X +
                Polynomial.C ((s : ZMod p) - (k : ZMod p)) * Polynomial.X ^ 2) =
            (Finset.Icc s (p - 1)).prod fun j =>
              1 + Polynomial.C ((s : ZMod p) - (j : ZMod p)) * Polynomial.X +
                Polynomial.C (j : ZMod p) * Polynomial.X ^ 2 := by
          refine Finset.prod_bij (fun k _ => p + s - k) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_Icc] at hk ⊢
            omega
          · intro k1 hk1 k2 hk2 h
            rw [Finset.mem_Icc] at hk1 hk2
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            exact ⟨p + s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have hc : ((p + s - k : ℕ) : ZMod p) = (s : ZMod p) - (k : ZMod p) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
            rw [hc]
            have hsk : (s : ZMod p) - ((s : ZMod p) - (k : ZMod p)) = (k : ZMod p) := by ring
            rw [hsk]
        rw [hreidx, map_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j hj
        have hj0 : (j : ZMod p) ≠ 0 := hjne j
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            (Finset.mem_Icc.mp hj).2⟩)
        have hys : s ≤ j := (Finset.mem_Icc.mp hj).1
        simp only [β, if_pos hys, α, map_sub, map_mul, map_one]
        have hmul : Polynomial.C (j : ZMod p) * Polynomial.C ((j : ZMod p)⁻¹) = 1 := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hj0, Polynomial.C_1]
        linear_combination -(1 + Polynomial.C (s : ZMod p) * Polynomial.X) * hmul
      have hmid_fac :
          1 + Polynomial.C (s : ZMod p) * Polynomial.X =
            Polynomial.C (s : ZMod p) * (Polynomial.C ((s : ZMod p)⁻¹) + Polynomial.X) := by
        rw [mul_add, ← Polynomial.C_mul, mul_inv_cancel₀ hsne, Polynomial.C_1]
      have hunion : Finset.Icc 1 (p - 1) = Finset.Icc 1 (s - 1) ∪ Finset.Icc s (p - 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (s - 1)) (Finset.Icc s (p - 1)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_Icc] at h1 h2
        omega
      have hQsplit :
          ((Finset.Icc 1 (s - 1)).prod fun j =>
              Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2) *
            ((Finset.Icc s (p - 1)).prod fun j =>
              Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2) = Q := by
        simp only [Q, hunion, Finset.prod_union hdisj]
      have hWsplit :
          ((Finset.Icc 1 (s - 1)).prod fun j => (j : ZMod p)) *
            ((Finset.Icc s (p - 1)).prod fun j => (j : ZMod p)) = -1 := by
        rw [← Finset.prod_union hdisj, ← hunion]
        exact prod_nonzero_zmod_eq_neg_one hp
      rw [hlo, hhi, hmid_fac]
      calc
        Polynomial.C ((Finset.Icc 1 (s - 1)).prod fun j => (j : ZMod p)) *
            ((Finset.Icc 1 (s - 1)).prod fun j =>
              Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2) *
            (Polynomial.C (s : ZMod p) * (Polynomial.C ((s : ZMod p)⁻¹) + Polynomial.X) *
              (Polynomial.C ((Finset.Icc s (p - 1)).prod fun j => (j : ZMod p)) *
                ((Finset.Icc s (p - 1)).prod fun j =>
                  Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2)))
            = Polynomial.C ((Finset.Icc 1 (s - 1)).prod fun j => (j : ZMod p)) *
                Polynomial.C ((Finset.Icc s (p - 1)).prod fun j => (j : ZMod p)) *
                Polynomial.C (s : ZMod p) *
                (Polynomial.C ((s : ZMod p)⁻¹) + Polynomial.X) *
                (((Finset.Icc 1 (s - 1)).prod fun j =>
                    Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X + Polynomial.X ^ 2) *
                  ((Finset.Icc s (p - 1)).prod fun j =>
                    Polynomial.C (β j) + Polynomial.C (α j) * Polynomial.X +
                      Polynomial.X ^ 2)) := by ring
        _ = Polynomial.C (-(s : ZMod p)) *
              (Polynomial.C ((s : ZMod p)⁻¹) + Polynomial.X) * Q := by
              rw [hQsplit, ← Polynomial.C_mul, hWsplit, ← Polynomial.C_mul, neg_one_mul]
    have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by
      rw [Nat.card_Icc]
      omega
    rcases prod_quad_top_three (Finset.Icc 1 (p - 1)) α β with ⟨hQgt, hQ0, hQ1, hQ2⟩
    rw [hcard] at hQgt hQ0 hQ1 hQ2
    have hQ1' := hQ1 (by omega)
    have hQ2' := hQ2 (by omega)
    have hsum_α : (Finset.Icc 1 (p - 1)).sum α = 1 := by
      simp only [α, Finset.sum_sub_distrib, ← Finset.mul_sum, hsuminv, mul_zero, zero_sub,
        Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hc, neg_neg]
    have hsum_α2 :
        ((Finset.Icc 1 (p - 1)).sum fun j => α j ^ 2) = (s : ZMod p) ^ 2 * H2 - 1 := by
      have hexp : ∀ j : ℕ, α j ^ 2 =
          (s : ZMod p) ^ 2 * ((j : ZMod p)⁻¹) ^ 2 -
            (2 : ZMod p) * (s : ZMod p) * (j : ZMod p)⁻¹ + 1 := by
        intro j
        simp only [α]
        ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsuminv,
        mul_zero, sub_zero, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, H2]
      have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hc]
      ring
    have hsum_β :
        (Finset.Icc 1 (p - 1)).sum β =
          (Finset.Icc s (p - 1)).sum fun j => (j : ZMod p)⁻¹ := by
      simp only [β]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hcoeffB : ∀ m : ℕ, 1 ≤ m →
        (blockNumPoly p (s - 1)).coeff m =
          -(s : ZMod p) * ((s : ZMod p)⁻¹ * Q.coeff m + Q.coeff (m - 1)) := by
      intro m hm
      rw [hdirect, mul_assoc, Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, poly_coeff_X_mul, if_neg (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      rw [hcoeffB m (by omega), hQgt m (by omega), hQgt (m - 1) (by omega)]
      ring
    · rw [hcoeffB (2 * p - 1) (by omega), hQgt (2 * p - 1) (by omega)]
      have hm1 : 2 * p - 1 - 1 = 2 * (p - 1) := by omega
      rw [hm1, hQ0]
      ring
    · rw [hcoeffB (2 * p - 2) (by omega)]
      have hm0 : 2 * p - 2 = 2 * (p - 1) := by omega
      have hm1 : 2 * p - 2 - 1 = 2 * (p - 1) - 1 := by omega
      rw [hm1, hm0, hQ0, hQ1', hsum_α, mul_one, mul_add, neg_mul, mul_inv_cancel₀ hsne]
      ring
    · rw [hcoeffB (2 * p - 3) (by omega)]
      have hm0 : 2 * p - 3 = 2 * (p - 1) - 1 := by omega
      have hm1 : 2 * p - 3 - 1 = 2 * (p - 1) - 2 := by omega
      rw [hm1, hm0, hQ1', hsum_α]
      rw [hsum_α, hsum_α2, hsum_β] at hQ2'
      have hs_inv : (s : ZMod p) * (s : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hsne
      linear_combination -(s : ZMod p) * hQ2' - (2 : ZMod p) * hs_inv
  have hrange_split : ∀ f : ℕ → ZMod p,
      (Finset.range p).sum f =
        ((Finset.Icc 1 (p - 1)).sum fun s => f (s - 1)) + f (p - 1) := by
    intro f
    have hsr : (Finset.range p).sum f = (Finset.range (p - 1)).sum f + f (p - 1) := by
      have h0 := Finset.sum_range_succ f (p - 1)
      have hp1 : p - 1 + 1 = p := by omega
      simpa only [hp1] using h0
    rw [hsr]
    congr 1
    refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Icc]
      omega
    · intro a1 _ a2 _ h
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro a _
      simp
  have hlast_coeff : ∀ m : ℕ,
      (blockNumPoly p (p - 1)).coeff m =
        if p - 1 ≤ m ∧ m ≤ 2 * p - 2 then -1 else 0 := by
    intro m
    rw [hlast, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hm : p - 1 ≤ m ∧ m ≤ 2 * p - 2
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        exact if_neg hjm.symm
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Icc.mpr hm)
    · rw [if_neg hm, Finset.sum_eq_zero, neg_zero]
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact if_neg (by omega)
  have hcard1 : ((Finset.Icc 1 (p - 1)).card : ZMod p) = -1 := by
    have hc : (Finset.Icc 1 (p - 1)).card = p - 1 := by
      rw [Nat.card_Icc]
      omega
    rw [hc, Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · intro m hm
    unfold primeNumPoly
    rw [Polynomial.finsetSum_coeff, hrange_split]
    by_cases hm1 : m = 2 * p - 2
    · subst hm1
      rw [hlast_coeff (2 * p - 2), if_pos ⟨by omega, le_rfl⟩]
      have hsum_mid :
          ((Finset.Icc 1 (p - 1)).sum fun s => (blockNumPoly p (s - 1)).coeff (2 * p - 2)) = 1 := by
        have hrw :
            ((Finset.Icc 1 (p - 1)).sum fun s => (blockNumPoly p (s - 1)).coeff (2 * p - 2)) =
              (Finset.Icc 1 (p - 1)).sum fun s => (-(s : ZMod p) - 1) :=
          Finset.sum_congr rfl (fun s hs => (hmid s hs).2.2.1)
        rw [hrw, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum1, neg_zero, zero_sub,
          Finset.sum_const, nsmul_eq_mul, mul_one, hcard1, neg_neg]
      rw [hsum_mid, add_neg_cancel]
    · by_cases hm2 : m = 2 * p - 1
      · subst hm2
        rw [hlast_coeff (2 * p - 1), if_neg (by omega), add_zero]
        have hrw :
            ((Finset.Icc 1 (p - 1)).sum fun s => (blockNumPoly p (s - 1)).coeff (2 * p - 1)) =
              (Finset.Icc 1 (p - 1)).sum fun s => -(s : ZMod p) :=
          Finset.sum_congr rfl (fun s hs => (hmid s hs).2.1)
        rw [hrw, Finset.sum_neg_distrib, hsum1, neg_zero]
      · have hge : 2 * p ≤ m := by omega
        rw [hlast_coeff m, if_neg (by omega), add_zero]
        apply Finset.sum_eq_zero
        intro s hs
        exact (hmid s hs).1 m hge
  · apply mul_left_cancel₀ h2ne
    have hrhs : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
      have heven : 2 * ((p + 1) / 2) = p + 1 := by
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        omega
      calc
        (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)
            = ((2 * ((p + 1) / 2) : ℕ) : ZMod p) := by rw [Nat.cast_mul, Nat.cast_ofNat]
        _ = ((p + 1 : ℕ) : ZMod p) := by rw [heven]
        _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rw [hrhs]
    unfold primeNumPoly
    rw [Polynomial.finsetSum_coeff, hrange_split, mul_add, Finset.mul_sum,
      hlast_coeff (2 * p - 3), if_pos ⟨by omega, by omega⟩]
    have hrw :
        ((Finset.Icc 1 (p - 1)).sum fun s =>
          (2 : ZMod p) * (blockNumPoly p (s - 1)).coeff (2 * p - 3)) =
        (Finset.Icc 1 (p - 1)).sum fun s =>
          (-(2 : ZMod p) * (s : ZMod p) + H2 * (s : ZMod p) ^ 3 - 2 -
            (2 : ZMod p) * (s : ZMod p) *
              ((Finset.Icc s (p - 1)).sum fun j => (j : ZMod p)⁻¹)) :=
      Finset.sum_congr rfl (fun s hs => (hmid s hs).2.2.2)
    rw [hrw]
    have hdouble :
        ((Finset.Icc 1 (p - 1)).sum fun s =>
          (2 : ZMod p) * (s : ZMod p) *
            ((Finset.Icc s (p - 1)).sum fun j => (j : ZMod p)⁻¹)) = -1 := by
      have hswap :
          ((Finset.Icc 1 (p - 1)).sum fun s =>
            (2 : ZMod p) * (s : ZMod p) *
              ((Finset.Icc s (p - 1)).sum fun j => (j : ZMod p)⁻¹)) =
          (Finset.Icc 1 (p - 1)).sum fun j =>
            (j : ZMod p)⁻¹ * ((Finset.Icc 1 j).sum fun s => (2 : ZMod p) * (s : ZMod p)) := by
        have h1 :
            ((Finset.Icc 1 (p - 1)).sum fun s =>
              (2 : ZMod p) * (s : ZMod p) *
                ((Finset.Icc s (p - 1)).sum fun j => (j : ZMod p)⁻¹)) =
            ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter
              (fun sj : ℕ × ℕ => sj.1 ≤ sj.2)).sum
              (fun sj => (2 : ZMod p) * (sj.1 : ZMod p) * (sj.2 : ZMod p)⁻¹) := by
          rw [Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
          omega
        have h2 :
            ((Finset.Icc 1 (p - 1)).sum fun j =>
              (j : ZMod p)⁻¹ * ((Finset.Icc 1 j).sum fun s => (2 : ZMod p) * (s : ZMod p))) =
            ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter
              (fun sj : ℕ × ℕ => sj.1 ≤ sj.2)).sum
              (fun sj => (2 : ZMod p) * (sj.1 : ZMod p) * (sj.2 : ZMod p)⁻¹) := by
          rw [Finset.sum_filter, Finset.sum_product_right]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun s _ => by ring)
          ext s
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          omega
        rw [h1, h2]
      have htri : ∀ j : ℕ,
          ((Finset.Icc 1 j).sum fun s => (2 : ZMod p) * (s : ZMod p)) =
            (j : ZMod p) * ((j : ZMod p) + 1) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, Nat.cast_succ]
          ring
      rw [hswap]
      have hsimp :
          ((Finset.Icc 1 (p - 1)).sum fun j =>
            (j : ZMod p)⁻¹ * ((Finset.Icc 1 j).sum fun s => (2 : ZMod p) * (s : ZMod p))) =
          (Finset.Icc 1 (p - 1)).sum fun j => ((j : ZMod p) + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj0 : (j : ZMod p) ≠ 0 := by
          intro h
          have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
          have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd
          omega
        rw [htri j, ← mul_assoc, inv_mul_cancel₀ hj0, one_mul]
      rw [hsimp, Finset.sum_add_distrib, hsum1, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one, hcard1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ht1 :
        ((Finset.Icc 1 (p - 1)).sum fun s => -(2 : ZMod p) * (s : ZMod p)) = 0 := by
      rw [← Finset.mul_sum, hsum1, mul_zero]
    have ht2 :
        ((Finset.Icc 1 (p - 1)).sum fun s => H2 * (s : ZMod p) ^ 3) = 0 := by
      rw [← Finset.mul_sum, hsum3, mul_zero]
    have ht3 : ((Finset.Icc 1 (p - 1)).sum fun _ => (2 : ZMod p)) = -2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard1]
      ring
    rw [ht1, ht2, ht3, hdouble]
    ring

/-- Exact degree and leading coefficient of the prime numerator: for every odd prime `p`,
`primeNumPoly p` has exact degree `2*p - 3` (strictly less than `deg(primeDenPoly p) = 2*p - 2`)
and exact leading coefficient `(p + 1) / 2` in `ZMod p`. -/
theorem primeNumPoly_natDegree_and_leadingCoeff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (primeNumPoly p).natDegree = 2 * p - 3 ∧
      (primeNumPoly p).leadingCoeff = (((p + 1) / 2 : ℕ) : ZMod p) ∧
      (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
  rcases blockNumPoly_odd_prime_top hp hp2 with ⟨hzero, hlead⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hne : (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have heven : 2 * ((p + 1) / 2) = p + 1 := by
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      omega
    have h1 : (1 : ZMod p) = 0 := by
      calc
        (1 : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by
            rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
        _ = ((2 * ((p + 1) / 2) : ℕ) : ZMod p) := by rw [heven]
        _ = (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) := by rw [Nat.cast_mul]; norm_num
        _ = 0 := by rw [h, mul_zero]
    have hfact : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero h1
  have hdeg : (primeNumPoly p).natDegree = 2 * p - 3 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      exact hzero m (by omega)
    · rw [hlead]
      exact hne
  refine ⟨hdeg, ?_, hne⟩
  rw [Polynomial.leadingCoeff, hdeg, hlead]

private lemma coeff_primeDenPoly_mul_ogfMod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (primeNumPoly p).coeff n =
      (seqA n : ZMod p) -
        ((Finset.Icc (p - 1) (2 * p - 2)).filter (fun j => j ≤ n)).sum
          (fun j => (seqA (n - j) : ZMod p)) := by
  have hrat := congrArg (PowerSeries.coeff n) (ogfMod_prime_rational hp)
  rw [Polynomial.coeff_coe] at hrat
  rw [← hrat]
  unfold primeDenPoly
  rw [Polynomial.coe_sub, Polynomial.coe_one, poly_coe_sum, sub_mul, one_mul, map_sub,
    coeff_ogfMod, Finset.sum_mul, map_sum]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjn
  · rw [coeff_ogfMod]
  · rfl

/-- Universal odd-prime linear recurrence: for every odd prime `p` and every `n >= 2*p - 2`,
`a(n) == sum_{j=p-1..2*p-2} a(n - j) (mod p)`. -/
theorem seqA_mod_prime_recurrence {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hn : 2 * p - 2 ≤ n) :
    (seqA n : ZMod p) =
      (Finset.Icc (p - 1) (2 * p - 2)).sum fun j => (seqA (n - j) : ZMod p) := by
  have h0 := (blockNumPoly_odd_prime_top hp hp2).1 n hn
  rw [coeff_primeDenPoly_mul_ogfMod hp n] at h0
  have hfilt :
      (Finset.Icc (p - 1) (2 * p - 2)).filter (fun j => j ≤ n) =
        Finset.Icc (p - 1) (2 * p - 2) := by
    apply Finset.filter_true_of_mem
    intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  rw [hfilt] at h0
  exact sub_eq_zero.mp h0

/-- Sharpness of the threshold `2*p - 2` in the universal odd-prime linear recurrence: at
`n = 2*p - 3`, the recurrence defect equals `(p + 1) / 2 != 0` in `ZMod p`. -/
theorem seqA_mod_prime_recurrence_sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (seqA (2 * p - 3) : ZMod p) -
        ((Finset.Icc (p - 1) (2 * p - 3)).sum fun j => (seqA (2 * p - 3 - j) : ZMod p)) =
      (((p + 1) / 2 : ℕ) : ZMod p) ∧
    (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
  have hlead := (blockNumPoly_odd_prime_top hp hp2).2
  have hne := (primeNumPoly_natDegree_and_leadingCoeff hp hp2).2.2
  rw [coeff_primeDenPoly_mul_ogfMod hp (2 * p - 3)] at hlead
  have hfilt :
      (Finset.Icc (p - 1) (2 * p - 2)).filter (fun j => j ≤ 2 * p - 3) =
        Finset.Icc (p - 1) (2 * p - 3) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt] at hlead
  exact ⟨hlead, hne⟩

private lemma int_modEq_iff_zmod_eq (m : ℕ) (x y : ℤ) :
    x ≡ y [ZMOD (m : ℤ)] ↔ (x : ZMod m) = (y : ZMod m) :=
  (ZMod.intCast_eq_intCast_iff x y m).symm

/-- Universal pure periodicity modulo odd primes: for every odd prime `p`, `(a(n) mod p)_{n >= 0}`
is purely periodic from `n = 0` with a period `1 <= T <= p^(2*p - 2)`. -/
theorem seqA_mod_prime_purely_periodic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ p ^ (2 * p - 2) ∧ IsPeriodicModFrom p T 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set d := 2 * p - 2
  have hd : 1 ≤ d := by omega
  let state : ℕ → Fin d → ZMod p := fun k i => (seqA (k + i.1) : ZMod p)
  have hcard : Fintype.card (Fin d → ZMod p) < (Finset.range (p ^ d + 1)).card := by
    simp [ZMod.card p]
  obtain ⟨k1, hk1, k2, hk2, hne, hst⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => Finset.mem_univ (state k))
  rw [Finset.mem_range] at hk1 hk2
  have hex : ∃ a T : ℕ, 1 ≤ T ∧ T ≤ p ^ d ∧ state (a + T) = state a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨k1, k2 - k1, by omega, by omega, ?_⟩
      have hsum : k1 + (k2 - k1) = k2 := by omega
      rw [hsum]
      exact hst.symm
    · refine ⟨k2, k1 - k2, by omega, by omega, ?_⟩
      have hsum : k2 + (k1 - k2) = k1 := by omega
      rw [hsum]
      exact hst
  rcases hex with ⟨a, T, hT1, hTle, hstT⟩
  have hback : ∀ b : ℕ, state (b + 1 + T) = state (b + 1) → state (b + T) = state b := by
    intro b hb
    funext i
    by_cases hi : 0 < i.1
    · have hj := congrFun hb ⟨i.1 - 1, by omega⟩
      simp only [state] at hj ⊢
      have e1 : b + 1 + T + (i.1 - 1) = b + T + i.1 := by omega
      have e2 : b + 1 + (i.1 - 1) = b + i.1 := by omega
      rwa [e1, e2] at hj
    · have hi0 : i.1 = 0 := by omega
      simp only [state, hi0, add_zero]
      have hrec1 := seqA_mod_prime_recurrence hp hp2 (n := b + T + d) (by omega)
      have hrec2 := seqA_mod_prime_recurrence hp hp2 (n := b + d) (by omega)
      have hsplit : ∀ c : ℕ,
          ((Finset.Icc (p - 1) (2 * p - 2)).sum fun j => (seqA (c + d - j) : ZMod p)) =
            ((Finset.Icc (p - 1) (2 * p - 3)).sum fun j => (seqA (c + d - j) : ZMod p)) +
              (seqA c : ZMod p) := by
        intro c
        have htop : 2 * p - 3 + 1 = 2 * p - 2 := by omega
        rw [← htop, Finset.sum_Icc_succ_top (by omega : p - 1 ≤ 2 * p - 3 + 1), htop]
        have hsub : c + d - (2 * p - 2) = c := by omega
        rw [hsub]
      rw [hsplit (b + T)] at hrec1
      rw [hsplit b] at hrec2
      have htop_eq : (seqA (b + T + d) : ZMod p) = (seqA (b + d) : ZMod p) := by
        have hj := congrFun hb ⟨d - 1, by omega⟩
        simp only [state] at hj
        have e1 : b + 1 + T + (d - 1) = b + T + d := by omega
        have e2 : b + 1 + (d - 1) = b + d := by omega
        rwa [e1, e2] at hj
      have hmid_eq :
          ((Finset.Icc (p - 1) (2 * p - 3)).sum fun j => (seqA (b + T + d - j) : ZMod p)) =
            ((Finset.Icc (p - 1) (2 * p - 3)).sum fun j => (seqA (b + d - j) : ZMod p)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hk := congrFun hb ⟨d - j - 1, by omega⟩
        simp only [state] at hk
        have e1 : b + 1 + T + (d - j - 1) = b + T + d - j := by omega
        have e2 : b + 1 + (d - j - 1) = b + d - j := by omega
        rwa [e1, e2] at hk
      rw [htop_eq, hmid_eq] at hrec1
      linear_combination hrec2 - hrec1
  have hzero_state : state T = state 0 := by
    have hdesc : ∀ k : ℕ, state (a - k + T) = state (a - k) := by
      intro k
      induction k with
      | zero => simpa using hstT
      | succ k ih =>
        by_cases hka : k < a
        · have heq : a - (k + 1) + 1 = a - k := by omega
          rw [← heq] at ih
          exact hback (a - (k + 1)) ih
        · have h1 : a - (k + 1) = 0 := by omega
          have h2 : a - k = 0 := by omega
          rw [h1]
          rwa [h2] at ih
    simpa using hdesc a
  have hfwd : ∀ n : ℕ, state (n + T) = state n := by
    intro n
    induction n with
    | zero => simpa using hzero_state
    | succ n ih =>
      funext i
      by_cases hi : i.1 + 1 < d
      · have hj := congrFun ih ⟨i.1 + 1, hi⟩
        simp only [state] at hj ⊢
        have e1 : n + T + (i.1 + 1) = n + 1 + T + i.1 := by omega
        have e2 : n + (i.1 + 1) = n + 1 + i.1 := by omega
        rwa [e1, e2] at hj
      · have hid : i.1 = d - 1 := by omega
        simp only [state, hid]
        have e1 : n + 1 + T + (d - 1) = n + T + d := by omega
        have e2 : n + 1 + (d - 1) = n + d := by omega
        rw [e1, e2, seqA_mod_prime_recurrence hp hp2 (by omega),
          seqA_mod_prime_recurrence hp hp2 (by omega)]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hk := congrFun ih ⟨d - j, by omega⟩
        simp only [state] at hk
        have f1 : n + T + (d - j) = n + T + d - j := by omega
        have f2 : n + (d - j) = n + d - j := by omega
        rwa [f1, f2] at hk
  refine ⟨T, hT1, hTle, ?_⟩
  intro n _
  rw [int_modEq_iff_zmod_eq]
  have h0 := congrFun (hfwd n) ⟨0, by omega⟩
  simpa [state] using h0

/-! ## Section 3: Prime-power lifting, denominator periodicity, and universal all-`m` periodicity -/

private lemma blockDenPoly_map_prime {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (a : ℕ) :
    Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p))
        (blockDenPoly (p ^ r) a) =
      primeDenPoly p ^ p ^ (r - 1) := by
  set φ := ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)
  have hgroup : ∀ f : ZMod p → Polynomial (ZMod p),
      ((Finset.Icc 1 (p ^ r)).prod fun k => f (k : ZMod p)) =
        ((Finset.Icc 1 p).prod fun k => f (k : ZMod p)) ^ p ^ (r - 1) := by
    intro f
    have hpow : p ^ r = p ^ (r - 1) * p := by
      conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ]
    rw [hpow]
    set Q := p ^ (r - 1)
    induction Q with
    | zero => simp
    | succ q ih =>
      have hlen : (q + 1) * p = q * p + p := by ring
      rw [hlen]
      have hunion : Finset.Icc 1 (q * p + p) =
          Finset.Icc 1 (q * p) ∪ Finset.Icc (q * p + 1) (q * p + p) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * p)) (Finset.Icc (q * p + 1) (q * p + p)) := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        rw [Finset.mem_Icc] at h1 h2
        omega
      rw [hunion, Finset.prod_union hdisj, ih, pow_succ]
      congr 1
      refine Finset.prod_bij (fun k _ => k - q * p) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 h
        rw [Finset.mem_Icc] at hk1 hk2
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨q * p + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hcast : ((k - q * p : ℕ) : ZMod p) = (k : ZMod p) := by
          have hadd : k = q * p + (k - q * p) := by omega
          conv_rhs => rw [hadd]
          simp [Nat.cast_add, Nat.cast_mul]
        rw [hcast]
  have hfact : Fact p.Prime := ⟨hp⟩
  unfold blockDenPoly
  have hCnat : ∀ k : ℕ,
      Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p))
        (Polynomial.C (k : ZMod (p ^ r))) = Polynomial.C (k : ZMod p) := by
    intro k
    rw [Polynomial.map_C, map_natCast]
  have hCsub : ∀ k : ℕ,
      Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p))
        (Polynomial.C ((a + 1 : ZMod (p ^ r)) - (k : ZMod (p ^ r)))) =
        Polynomial.C ((a + 1 : ZMod p) - (k : ZMod p)) := by
    intro k
    rw [Polynomial.map_C, map_sub, map_add, map_natCast, map_one, map_natCast]
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_prod, Polynomial.map_prod]
  dsimp only [φ]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, hCnat, hCsub]
  rw [hgroup (fun c => 1 + Polynomial.C c * Polynomial.X +
        Polynomial.C ((a + 1 : ZMod p) - c) * Polynomial.X ^ 2),
    hgroup (fun c => Polynomial.C c + Polynomial.C ((a + 1 : ZMod p) - c) * Polynomial.X)]
  have hxp : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ r) =
      (Polynomial.X ^ p) ^ p ^ (r - 1) := by
    rw [← pow_mul, mul_comm, ← pow_succ, show r - 1 + 1 = r by omega]
  rw [hxp, ← mul_pow]
  have hsub_p : ∀ (x y : Polynomial (ZMod p)) (k : ℕ),
      x ^ p ^ k - y ^ p ^ k = (x - y) ^ p ^ k := by
    intro x y k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul, ← sub_pow_char, ih, ← pow_mul]
  rw [hsub_p]
  congr 1
  exact blockDenPoly_prime hp a

private lemma dvd_poly_sub_of_map_zmod_eq {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {P Q : Polynomial (ZMod (p ^ r))}
    (h : Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)) P =
      Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)) Q) :
    ∃ W : Polynomial (ZMod (p ^ r)), P = Q - (p : Polynomial (ZMod (p ^ r))) * W := by
  have hnez : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hcoeff : ∀ n : ℕ, ∃ c : ZMod (p ^ r), Q.coeff n - P.coeff n = (p : ZMod (p ^ r)) * c := by
    intro n
    have hn := congrArg (fun f => Polynomial.coeff f n) h
    simp only [Polynomial.coeff_map] at hn
    set d : ZMod (p ^ r) := Q.coeff n - P.coeff n
    have hd : (d.val : ZMod p) = 0 := by
      have hcast : ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) d = 0 := by
        simp [d, map_sub, hn]
      have hv : d = (d.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val d).symm
      rw [hv, map_natCast] at hcast
      exact hcast
    rcases (ZMod.natCast_eq_zero_iff d.val p).mp hd with ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ r)), ?_⟩
    calc
      d = (d.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val d).symm
      _ = ((p * q : ℕ) : ZMod (p ^ r)) := by rw [hq]
      _ = (p : ZMod (p ^ r)) * (q : ZMod (p ^ r)) := Nat.cast_mul p q
  refine ⟨((Q - P).support).sum fun n =>
    Polynomial.monomial n (if hp0 : p = 0 then 0 else (((Q.coeff n - P.coeff n).val / p : ℕ) :
      ZMod (p ^ r))), ?_⟩
  ext n
  rw [Polynomial.coeff_sub]
  have hpC : (p : Polynomial (ZMod (p ^ r))) = Polynomial.C (p : ZMod (p ^ r)) := by
    simp
  rw [hpC, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hmem : n ∈ (Q - P).support
  · rw [Finset.sum_eq_single n (fun b _ hbn => if_neg hbn) (fun hn => absurd hmem hn),
      if_pos rfl]
    rcases hcoeff n with ⟨_, _⟩
    have hn := congrArg (fun f => Polynomial.coeff f n) h
    simp only [Polynomial.coeff_map] at hn
    set d : ZMod (p ^ r) := Q.coeff n - P.coeff n
    have hd : p ∣ d.val := by
      apply (ZMod.natCast_eq_zero_iff d.val p).mp
      have hcast : ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) d = 0 := by
        simp [d, map_sub, hn]
      have hv : d = (d.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val d).symm
      rw [hv, map_natCast] at hcast
      exact hcast
    by_cases hp0 : p = 0
    · subst hp0
      simp only [zero_dvd_iff] at hd
      have hd0 : d = 0 := (ZMod.val_eq_zero d).mp hd
      simp only [dite_true, mul_zero, sub_zero]
      exact (sub_eq_zero.mp hd0).symm
    · rw [dif_neg hp0, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      simp [d]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun hbn : b = n => hmem (hbn ▸ hb))), mul_zero,
      sub_zero]
    rw [Polynomial.mem_support_iff, not_not, Polynomial.coeff_sub] at hmem
    exact (sub_eq_zero.mp hmem).symm

/-- Prime-power cyclotomic-type rationality: for every prime `p` and every `r >= 1`,
`(primeDenLiftPoly p (p^r))^(r * p^(r - 1)) * ogfMod (p^r)` is a polynomial over `ZMod (p^r)`. -/
theorem ogfMod_prime_pow_rational {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    ∃ Q : Polynomial (ZMod (p ^ r)),
      ((primeDenLiftPoly p (p ^ r) ^ (r * p ^ (r - 1)) : Polynomial (ZMod (p ^ r))) :
          PowerSeries (ZMod (p ^ r))) *
        ogfMod (p ^ r) =
      (Q : PowerSeries (ZMod (p ^ r))) := by
  have hm : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  set V0 : Polynomial (ZMod (p ^ r)) := primeDenLiftPoly p (p ^ r) ^ p ^ (r - 1)
  have hmapV0 :
      Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)) V0 =
        primeDenPoly p ^ p ^ (r - 1) := by
    simp [V0, primeDenLiftPoly, primeDenPoly, Polynomial.map_sum]
  have hdvd : ∀ a : ℕ, ∃ M : Polynomial (ZMod (p ^ r)),
      blockDenPoly (p ^ r) a * M = V0 ^ r := by
    intro a
    have hmap := (blockDenPoly_map_prime hp hr a).trans hmapV0.symm
    rcases dvd_poly_sub_of_map_zmod_eq hp hr hmap with ⟨W, hW⟩
    refine ⟨(Finset.range r).sum fun t =>
      V0 ^ (r - 1 - t) * ((p : Polynomial (ZMod (p ^ r))) * W) ^ t, ?_⟩
    rw [hW]
    have htel : ∀ k : ℕ,
        (V0 - (p : Polynomial (ZMod (p ^ r))) * W) *
          ((Finset.range k).sum fun t =>
            V0 ^ (k - 1 - t) * ((p : Polynomial (ZMod (p ^ r))) * W) ^ t) =
        V0 ^ k - ((p : Polynomial (ZMod (p ^ r))) * W) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hprev :
            ((Finset.range k).sum fun t =>
              V0 ^ (k + 1 - 1 - t) * ((p : Polynomial (ZMod (p ^ r))) * W) ^ t) =
            V0 * (Finset.range k).sum fun t =>
              V0 ^ (k - 1 - t) * ((p : Polynomial (ZMod (p ^ r))) * W) ^ t := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mem_range] at ht
          have hexp : k + 1 - 1 - t = k - 1 - t + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hprev, mul_add, ← mul_assoc, mul_comm (V0 - _) V0, mul_assoc, ih]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        ring
    rw [htel r, mul_pow]
    have hpr : (p : Polynomial (ZMod (p ^ r))) ^ r = 0 := by
      rw [← Nat.cast_pow, ← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    rw [hpr, zero_mul, sub_zero]
  have hex_sum : ∀ S : Finset ℕ, (∀ a ∈ S, a < p ^ r) →
      ∃ Q : Polynomial (ZMod (p ^ r)),
        ((V0 ^ r : Polynomial (ZMod (p ^ r))) : PowerSeries (ZMod (p ^ r))) *
          S.sum (blockSeries (p ^ r)) =
        (Q : PowerSeries (ZMod (p ^ r))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _
      exact ⟨0, by simp⟩
    · intro a T haT ih hST
      rcases ih (fun b hb => hST b (Finset.mem_insert_of_mem hb)) with ⟨QT, hQT⟩
      rcases hdvd a with ⟨Ma, hMa⟩
      have ha : a ≤ p ^ r := le_of_lt (hST a (Finset.mem_insert_self a T))
      refine ⟨Ma * blockNumPoly (p ^ r) a + QT, ?_⟩
      rw [Finset.sum_insert haT, mul_add, hQT, ← hMa, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_mul]
      congr 1
      calc
        (blockDenPoly (p ^ r) a : PowerSeries (ZMod (p ^ r))) *
            (Ma : PowerSeries (ZMod (p ^ r))) * blockSeries (p ^ r) a
            = (Ma : PowerSeries (ZMod (p ^ r))) *
                ((blockDenPoly (p ^ r) a : PowerSeries (ZMod (p ^ r))) *
                  blockSeries (p ^ r) a) := by ring
        _ = (Ma : PowerSeries (ZMod (p ^ r))) *
              (blockNumPoly (p ^ r) a : PowerSeries (ZMod (p ^ r))) := by
              rw [blockDenPoly_mul_blockSeries hm ha]
  rcases hex_sum (Finset.range (p ^ r)) (fun a ha => Finset.mem_range.mp ha) with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  rw [ogfMod_eq_sum_blockSeries hm, show r * p ^ (r - 1) = p ^ (r - 1) * r by ring, pow_mul]
  exact hQ

private lemma prime_pow_dvd_power_sum {p r i : ℕ} (hr : 2 ≤ r) :
    p ^ (r - 2) ∣ (Finset.range (p ^ (r - 1))).sum fun j => j ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hpart :
        ((Finset.range (p ^ (m + 1 + 1))).sum fun j => j ^ i) =
          (Finset.range (p ^ (m + 1))).sum fun b =>
            (Finset.range p).sum fun u => (b + p ^ (m + 1) * u) ^ i := by
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun bu _ => bu.1 + p ^ (m + 1) * bu.2) ?_ ?_ ?_ ?_
      · intro bu hbu
        simp only [Finset.mem_sigma, Finset.mem_range] at hbu ⊢
        have h1 : p ^ (m + 1) * (bu.2 + 1) ≤ p ^ (m + 1) * p :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : p ^ (m + 1 + 1) = p ^ (m + 1) * p := pow_succ p (m + 1)
        linarith
      · intro x hx y hy heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
        set M := p ^ (m + 1)
        have hM : 0 < M := by
          have : 0 < x.1 + 1 := by omega
          omega
        have hm1 : (x.1 + M * x.2) % M = x.1 := by
          rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1]
        have hm2 : (y.1 + M * y.2) % M = y.1 := by
          rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy.1]
        have hb : x.1 = y.1 := by rw [← hm1, heq, hm2]
        have hu : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hM (by omega)
        cases x
        cases y
        simp only at hb hu
        subst hb
        subst hu
        rfl
      · intro j hj
        rw [Finset.mem_range] at hj
        set M := p ^ (m + 1)
        have hM : 0 < M := by
          by_cases hp0 : p = 0
          · subst hp0
            simp at hj
          · exact Nat.pos_of_ne_zero (pow_ne_zero _ hp0)
        refine ⟨⟨j % M, j / M⟩, ?_, Nat.mod_add_div j M⟩
        simp only [Finset.mem_sigma, Finset.mem_range]
        refine ⟨Nat.mod_lt j hM, ?_⟩
        apply (Nat.div_lt_iff_lt_mul hM).mpr
        rwa [mul_comm, ← pow_succ]
      · intro _ _
        rfl
    have hterm : ∀ b u : ℕ, p ^ (m + 1) ∣ (b + p ^ (m + 1) * u) ^ i - b ^ i := by
      intro b u
      have hge : b ^ i ≤ (b + p ^ (m + 1) * u) ^ i :=
        Nat.pow_le_pow_left (Nat.le_add_right _ _) i
      suffices hint : ((p ^ (m + 1) : ℕ) : ℤ) ∣
          (((b + p ^ (m + 1) * u) ^ i : ℕ) : ℤ) - ((b ^ i : ℕ) : ℤ) by
        rw [← Nat.cast_sub hge] at hint
        exact Int.natCast_dvd_natCast.mp hint
      have hdvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣
          (((b + p ^ (m + 1) * u : ℕ) : ℤ) - (b : ℤ)) := by
        refine ⟨(u : ℤ), ?_⟩
        push_cast
        ring
      simpa using dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ i)
    rw [show m + 1 + 2 - 1 = m + 1 + 1 by omega, hpart]
    have hsplit :
        ((Finset.range (p ^ (m + 1))).sum fun b =>
          (Finset.range p).sum fun u => (b + p ^ (m + 1) * u) ^ i) =
        p * ((Finset.range (p ^ (m + 1))).sum fun b => b ^ i) +
          (Finset.range (p ^ (m + 1))).sum fun b =>
            (Finset.range p).sum fun u => ((b + p ^ (m + 1) * u) ^ i - b ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      have hpb : p * b ^ i = (Finset.range p).sum fun _ => b ^ i := by simp
      rw [hpb, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      exact (Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_add_right _ _) i)).symm
    rw [hsplit]
    apply dvd_add
    · rw [pow_succ']
      have ih' : p ^ m ∣ (Finset.range (p * p ^ m)).sum fun b => b ^ i := by
        simpa [pow_succ'] using ih
      exact Nat.mul_dvd_mul_left p ih'
    · apply Finset.dvd_sum
      intro b _
      apply Finset.dvd_sum
      intro u _
      exact hterm b u

private lemma newton_elem_symm_identity {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι)
    (a : ι → R) (k : ℕ) (hk1 : 1 ≤ k) (hkS : k ≤ S.card) :
    let P : Polynomial R := S.prod fun j => Polynomial.X + Polynomial.C (a j)
    (k : R) * P.coeff (S.card - k) =
      (Finset.Icc 1 k).sum fun i =>
        (-1 : R) ^ (i - 1) * (S.sum fun j => a j ^ i) * P.coeff (S.card - (k - i)) := by
  intro P
  -- Derived from P.derivative = sum_{j in S} prod_{l != j} (X + a l), taking [X^(N - k)] after
  -- expanding P / (X + a j) = sum_{i >= 1} (-a j)^(i - 1) * X^(N - i) + ...:
  classical
  have hquot : ∀ j ∈ S, ∀ m : ℕ, m < S.card →
      ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff m =
        (Finset.range (S.card - m)).sum fun t =>
          (-a j) ^ t * P.coeff (m + 1 + t) := by
    intro j hj m hm
    set Q : Polynomial R := (S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)
    have hPQ : (Polynomial.X + Polynomial.C (a j)) * Q = P :=
      Finset.mul_prod_erase S (fun l => Polynomial.X + Polynomial.C (a l)) hj
    have hdegQ : Q.natDegree ≤ S.card - 1 := by
      have hd1 : ∀ l ∈ S.erase j, (Polynomial.X + Polynomial.C (a l)).natDegree ≤ 1 := fun l _ =>
        (Polynomial.natDegree_add_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; omega))
      calc
        Q.natDegree ≤ (S.erase j).sum fun l => (Polynomial.X + Polynomial.C (a l)).natDegree :=
          Polynomial.natDegree_prod_le (S.erase j) _
        _ ≤ (S.erase j).sum fun _ => 1 :=
          Finset.sum_le_sum (f := fun l => (Polynomial.X + Polynomial.C (a l)).natDegree) hd1
        _ = S.card - 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj]
    have hstep : ∀ d : ℕ, 1 ≤ d → d ≤ S.card →
        Q.coeff (S.card - d) =
          (Finset.range d).sum fun t => (-a j) ^ t * P.coeff (S.card - d + 1 + t) := by
      intro d hd1 hdS
      induction d with
      | zero => omega
      | succ d ih =>
        have hc := congrArg (fun f => Polynomial.coeff f (S.card - d)) hPQ
        rw [add_mul, Polynomial.coeff_add, poly_coeff_X_mul,
          if_neg (by omega : S.card - d ≠ 0), Polynomial.coeff_C_mul,
          show S.card - d - 1 = S.card - (d + 1) by omega] at hc
        by_cases hd0 : d = 0
        · subst hd0
          rw [zero_add, Finset.sum_range_one, pow_zero, one_mul]
          rw [zero_add, Nat.sub_zero] at hc
          have htop : Q.coeff S.card = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [htop, mul_zero, add_zero] at hc
          simpa [show S.card - 1 + 1 = S.card by omega] using hc
        · have hprev := ih (by omega) (by omega)
          have hsum_split :
              ((Finset.range (d + 1)).sum fun t =>
                (-a j) ^ t * P.coeff (S.card - (d + 1) + 1 + t)) =
              P.coeff (S.card - d) +
                (-a j) * (Finset.range d).sum fun t =>
                  (-a j) ^ t * P.coeff (S.card - d + 1 + t) := by
            rw [Finset.sum_range_succ', pow_zero, one_mul,
              show S.card - (d + 1) + 1 + 0 = S.card - d by omega, Finset.mul_sum, add_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            rw [pow_succ', show S.card - d + (t + 1) = S.card - d + 1 + t by omega]
            ring
          rw [hsum_split, ← hprev]
          linear_combination hc
    have hh := hstep (S.card - m) (by omega) (by omega)
    simpa [show S.card - (S.card - m) = m by omega] using hh
  have hderiv :
      (S.sum fun j => (S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)) =
        Polynomial.derivative P := by
    have hgen : ∀ T : Finset ι,
        (T.sum fun j => (T.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)) =
          Polynomial.derivative (T.prod fun l => Polynomial.X + Polynomial.C (a l)) := by
      intro T
      refine Finset.induction_on T (by simp) ?_
      intro x U hxU ih
      rw [Finset.prod_insert hxU, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul, ← ih,
        Finset.sum_insert hxU, Finset.erase_insert hxU, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjx : j ≠ x := fun h => hxU (h ▸ hj)
      rw [Finset.erase_insert_of_ne hjx.symm,
        Finset.prod_insert (fun h => hxU (Finset.mem_of_mem_erase h))]
    exact hgen S
  by_cases hklt : k < S.card
  · -- Repeat at k + 1 <= S.card!
    have hc1 := congrArg (fun f => Polynomial.coeff f (S.card - (k + 1))) hderiv
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_derivative,
      show S.card - (k + 1) + 1 = S.card - k by omega] at hc1
    have hrw1 :
        (S.sum fun j =>
          ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff
            (S.card - (k + 1))) =
        (S.card : R) * P.coeff (S.card - k) +
          (Finset.Icc 1 k).sum fun i =>
            (-1 : R) ^ i * (S.sum fun j => a j ^ i) * P.coeff (S.card - (k - i)) := by
      have h1 :
          (S.sum fun j =>
            ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff
              (S.card - (k + 1))) =
          S.sum fun j =>
            (Finset.range (k + 1)).sum fun t =>
              (-a j) ^ t * P.coeff (S.card - (k + 1) + 1 + t) := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa [show S.card - (S.card - (k + 1)) = k + 1 by omega] using
          hquot j hj (S.card - (k + 1)) (by omega)
      rw [h1, Finset.sum_comm, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, add_zero,
        show S.card - (k + 1) + 1 = S.card - k by omega, Finset.sum_const, nsmul_eq_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_range] at ht
        rw [Finset.mem_Icc]
        omega
      · intro t1 _ t2 _ h
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        rw [Finset.mem_range] at ht
        rw [← Finset.sum_mul,
          show S.card - k + (t + 1) = S.card - (k - (t + 1)) by omega]
        congr 1
        have hneg : ∀ j : ι, (-a j) ^ (t + 1) = (-1 : R) ^ (t + 1) * a j ^ (t + 1) :=
          fun j => by rw [neg_eq_neg_one_mul, mul_pow]
        simp_rw [hneg, ← Finset.mul_sum]
    have hcast : ((S.card - (k + 1) : ℕ) : R) + 1 = (S.card : R) - (k : R) := by
      have h1 : S.card - (k + 1) + 1 = S.card - k := by omega
      have h2 := congrArg (fun n : ℕ => (n : R)) h1
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : k ≤ S.card)] at h2
      exact h2
    rw [hrw1, hcast] at hc1
    have hneg_sum :
        ((Finset.Icc 1 k).sum fun i =>
          (-1 : R) ^ (i - 1) * (S.sum fun j => a j ^ i) * P.coeff (S.card - (k - i))) =
        -((Finset.Icc 1 k).sum fun i =>
          (-1 : R) ^ i * (S.sum fun j => a j ^ i) * P.coeff (S.card - (k - i))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hpow : (-1 : R) ^ i = -((-1 : R) ^ (i - 1)) := by
        conv_lhs => rw [show i = i - 1 + 1 by omega, pow_succ]
        ring
      rw [hpow]
      ring
    rw [hneg_sum]
    linear_combination hc1
  · -- Boundary case k = S.card via constant coefficients:
    have hk_eq : k = S.card := by omega
    subst hk_eq
    have hzero_sum :
        (S.sum fun j =>
          (-a j) * ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff 0) =
        -(S.card : R) * P.coeff 0 := by
      have hterm : ∀ j ∈ S,
          (-a j) * ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff 0 =
            -P.coeff 0 := by
        intro j hj
        have hPQ := congrArg (fun f => Polynomial.coeff f 0)
          (Finset.mul_prod_erase S (fun l => Polynomial.X + Polynomial.C (a l)) hj)
        rw [add_mul, Polynomial.coeff_add, poly_coeff_X_mul, if_pos rfl, zero_add,
          Polynomial.coeff_C_mul] at hPQ
        linear_combination -hPQ
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    have hexp0 :
        (S.sum fun j =>
          (-a j) * ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff 0) =
        -((Finset.Icc 1 S.card).sum fun i =>
          (-1 : R) ^ (i - 1) * (S.sum fun j => a j ^ i) * P.coeff (S.card - (S.card - i))) := by
      have h1 :
          (S.sum fun j =>
            (-a j) * ((S.erase j).prod fun l => Polynomial.X + Polynomial.C (a l)).coeff 0) =
          S.sum fun j =>
            (Finset.range S.card).sum fun t => (-a j) ^ (t + 1) * P.coeff (1 + t) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hquot j hj 0 (by omega), Nat.sub_zero, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [pow_succ', zero_add]
        ring
      rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_range] at ht
        rw [Finset.mem_Icc]
        omega
      · intro t1 _ t2 _ h
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        rw [Finset.mem_range] at ht
        rw [← Finset.sum_mul, show S.card - (S.card - (t + 1)) = 1 + t by omega]
        have hneg : ∀ j : ι, (-a j) ^ (t + 1) = -((-1 : R) ^ t * a j ^ (t + 1)) := fun j => by
          rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
          ring
        simp only [hneg, Nat.add_sub_cancel, Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
    rw [Nat.sub_self]
    rw [hexp0] at hzero_sum
    linear_combination hzero_sum

private lemma prime_pow_dvd_elem_symm_shift {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    let N := p ^ (r - 1)
    let GZ : Polynomial ℤ :=
      (Finset.range N).prod fun j => Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)
    ∀ k : ℕ, 1 ≤ k → k ≤ N → ((p ^ (r - 1) : ℕ) : ℤ) ∣ GZ.coeff (N - k) := by
  intro N GZ k hk1 hkN
  have hfact : Fact p.Prime := ⟨hp⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hkr : r - 1 ≤ k
    · have hgen : ∀ (S : Finset ℕ) (d : ℕ), d ≤ S.card →
          ((p : ℤ) ^ (S.card - d)) ∣
            ((S.prod fun j => Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ))).coeff d := by
        intro S
        refine Finset.induction_on S ?_ ?_
        · intro _ _
          simp
        · intro a T haT ihS d hd
          rw [Finset.prod_insert haT, Finset.card_insert_of_notMem haT, add_mul,
            Polynomial.coeff_add, poly_coeff_X_mul, Polynomial.coeff_C_mul]
          apply dvd_add
          · by_cases hd0 : d = 0
            · simp [hd0]
            · rw [if_neg hd0, show T.card + 1 - d = T.card - (d - 1) by omega]
              rw [Finset.card_insert_of_notMem haT] at hd
              exact ihS (d - 1) (by omega)
          · by_cases hdT : d ≤ T.card
            · rw [show T.card + 1 - d = (T.card - d) + 1 by omega, pow_succ', Nat.cast_mul,
                mul_assoc]
              exact mul_dvd_mul_left (p : ℤ) (dvd_mul_of_dvd_right (ihS d hdT) _)
            · have hdegH :
                  (T.prod fun j =>
                    Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)).natDegree = T.card := by
                have hd1 : ∀ j ∈ T,
                    (Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)).natDegree = 1 :=
                  fun j _ => Polynomial.natDegree_X_add_C _
                rw [Polynomial.natDegree_prod_of_monic _ _
                    (fun j _ => Polynomial.monic_X_add_C _),
                  Finset.sum_congr rfl hd1, Finset.sum_const, smul_eq_mul, mul_one]
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
              exact dvd_zero _
      have hh := hgen (Finset.range N) (N - k) (by rw [Finset.card_range]; omega)
      rw [Finset.card_range, show N - (N - k) = k by omega] at hh
      exact dvd_trans (by exact_mod_cast pow_dvd_pow p hkr) hh
    · set vk := padicValNat p k
      have hvk_lt : vk ≤ k - 1 := by
        have hle : p ^ vk ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
        have hpow : ∀ n : ℕ, n + 1 ≤ p ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ]
            have hp2 := hp.two_le
            nlinarith
        have := hpow vk
        omega
      have hnewt := newton_elem_symm_identity (Finset.range N) (fun j => ((p * j : ℕ) : ℤ))
        k hk1 (by simp [hkN])
      simp only [Finset.card_range] at hnewt
      have htop : GZ.coeff N = 1 := by
        have hmon : GZ.Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)
        have hdeg : GZ.natDegree = N := by
          have hd1 : ∀ j ∈ Finset.range N,
              (Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)).natDegree = 1 :=
            fun j _ => Polynomial.natDegree_X_add_C _
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _),
            Finset.sum_congr rfl hd1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
        rw [← hdeg]
        exact hmon.leadingCoeff
      have hsum_dvd :
          ((p ^ (r - 1 + vk) : ℕ) : ℤ) ∣ ((k : ℤ) * GZ.coeff (N - k)) := by
        rw [hnewt]
        apply Finset.dvd_sum
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hps : ((p ^ (r - 2 + i) : ℕ) : ℤ) ∣
            ((Finset.range N).sum fun j => ((p * j : ℕ) : ℤ) ^ i) := by
          have hrw :
              ((Finset.range N).sum fun j => ((p * j : ℕ) : ℤ) ^ i) =
                (((p ^ i * (Finset.range N).sum fun j => j ^ i) : ℕ) : ℤ) := by
            push_cast
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [hrw]
          exact Int.natCast_dvd_natCast.mpr (by
            rw [pow_add, mul_comm (p ^ (r - 2)) (p ^ i)]
            exact Nat.mul_dvd_mul_left (p ^ i) (prime_pow_dvd_power_sum hr))
        by_cases hik : i = k
        · subst hik
          rw [Nat.sub_self, Nat.sub_zero, htop, mul_one, mul_comm ((-1 : ℤ) ^ _)]
          refine dvd_mul_of_dvd_left (dvd_trans ?_ hps) _
          exact_mod_cast pow_dvd_pow p (by omega : r - 1 + vk ≤ r - 2 + i)
        · have hprev := ih (k - i) (by omega) (by omega) (by omega)
          have hprod := mul_dvd_mul hps hprev
          rw [← Nat.cast_mul, ← pow_add] at hprod
          have hrw :
              (-1 : ℤ) ^ (i - 1) * ((Finset.range N).sum fun j => ((p * j : ℕ) : ℤ) ^ i) *
                GZ.coeff (N - (k - i)) =
              (((Finset.range N).sum fun j => ((p * j : ℕ) : ℤ) ^ i) *
                GZ.coeff (N - (k - i))) * (-1 : ℤ) ^ (i - 1) := by ring
          rw [hrw]
          refine dvd_mul_of_dvd_left (dvd_trans ?_ hprod) _
          exact_mod_cast pow_dvd_pow p (by omega : r - 1 + vk ≤ r - 2 + i + (r - 1))
      by_cases hc0 : GZ.coeff (N - k) = 0
      · simp [hc0]
      · have hnat : p ^ (r - 1 + vk) ∣ k * (GZ.coeff (N - k)).natAbs := by
          have ha := Int.natAbs_dvd_natAbs.mpr hsum_dvd
          simpa [Int.natAbs_mul, Int.natAbs_pow] using ha
        have hv : r - 1 + vk ≤ vk + padicValNat p (GZ.coeff (N - k)).natAbs := by
          have hle := (padicValNat_dvd_iff_le (by
            have : 0 < (GZ.coeff (N - k)).natAbs := Int.natAbs_pos.mpr hc0
            positivity)).mp hnat
          rwa [padicValNat.mul (by omega) (Int.natAbs_ne_zero.mpr hc0)] at hle
        have hgoal : p ^ (r - 1) ∣ (GZ.coeff (N - k)).natAbs :=
          (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hc0)).mpr (by omega)
        exact Int.natAbs_dvd_natAbs.mp (by simpa using hgoal)

private lemma prod_prime_shift_invariant {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    {S : Type*} [CommRing S] [Algebra (ZMod (p ^ r)) S] (u v q : S) :
    ((Finset.range (p ^ (r - 1))).prod fun j =>
      u + (p : S) * ((j : S) * v + q * v)) =
    (Finset.range (p ^ (r - 1))).prod fun j =>
      u + (p : S) * ((j : S) * v) := by
  set N := p ^ (r - 1)
  have hN1 : 1 ≤ N := Nat.one_le_pow (r - 1) p hp.pos
  set GZ : Polynomial ℤ :=
    (Finset.range N).prod fun j => Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)
  have hGZ_deg : GZ.natDegree = N := by
    have hd1 : ∀ j ∈ Finset.range N,
        (Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)).natDegree = 1 :=
      fun j _ => Polynomial.natDegree_X_add_C _
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _),
      Finset.sum_congr rfl hd1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
  have hGZ_top : GZ.coeff N = 1 := by
    rw [← hGZ_deg]
    exact (Polynomial.monic_prod_of_monic _ _
      (fun j _ => Polynomial.monic_X_add_C _)).leadingCoeff
  have hhomog : ∀ w : S,
      ((Finset.range N).prod fun j => w + ((p * j : ℕ) : S) * v) =
        (Finset.range (N + 1)).sum fun m =>
          (GZ.coeff m : S) * w ^ m * v ^ (N - m) := by
    intro w
    have hgen : ∀ T : Finset ℕ,
        let P : Polynomial ℤ := T.prod fun j => Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)
        (T.prod fun j => w + ((p * j : ℕ) : S) * v) =
          (Finset.range (T.card + 1)).sum fun m =>
            (P.coeff m : S) * w ^ m * v ^ (T.card - m) := by
      intro T
      refine Finset.induction_on T ?_ ?_
      · simp
      · intro a U haU ihU
        set PU : Polynomial ℤ := U.prod fun j => Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)
        dsimp only at ihU ⊢
        rw [Finset.prod_insert haU, ihU, Finset.card_insert_of_notMem haU]
        set d := U.card
        have hdegPU : PU.natDegree = d := by
          have hd1 : ∀ j ∈ U, (Polynomial.X + Polynomial.C ((p * j : ℕ) : ℤ)).natDegree = 1 :=
            fun j _ => Polynomial.natDegree_X_add_C _
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _),
            Finset.sum_congr rfl hd1, Finset.sum_const, smul_eq_mul, mul_one]
        have hrhs :
            ((Finset.range (d + 1 + 1)).sum fun m =>
              ((((Polynomial.X + Polynomial.C ((p * a : ℕ) : ℤ)) * PU).coeff m : ℤ) : S) *
                w ^ m * v ^ (d + 1 - m)) =
            ((Finset.range (d + 1)).sum fun k =>
              (PU.coeff k : S) * w ^ (k + 1) * v ^ (d - k)) +
            ((Finset.range (d + 1)).sum fun m =>
              ((p * a : ℕ) : S) * (PU.coeff m : S) * w ^ m * v ^ (d + 1 - m)) := by
          have hexp : ∀ m : ℕ,
              ((((Polynomial.X + Polynomial.C ((p * a : ℕ) : ℤ)) * PU).coeff m : ℤ) : S) =
                (if m = 0 then 0 else (PU.coeff (m - 1) : S)) +
                  ((p * a : ℕ) : S) * (PU.coeff m : S) := by
            intro m
            rw [add_mul, Polynomial.coeff_add, poly_coeff_X_mul, Polynomial.coeff_C_mul]
            push_cast
            split_ifs <;> simp
          simp_rw [hexp, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_range_succ']
            simp only [ite_true, zero_mul, add_zero, Nat.add_one_ne_zero, ite_false,
              Nat.add_sub_cancel, Nat.reduceSubDiff]
          · rw [Finset.sum_range_succ]
            have htopU : PU.coeff (d + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [htopU]
        simp_rw [Finset.prod_insert haU]
        rw [hrhs, add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro k _
          rw [pow_succ]
          ring
        · apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_range] at hm
          rw [show d + 1 - m = (d - m) + 1 by omega, pow_succ]
          ring
    simpa [GZ] using hgen (Finset.range N)
  have hcast0 : ∀ z : ℤ, ((p ^ r : ℕ) : ℤ) ∣ z → (z : S) = 0 := by
    intro z hz
    have h0 : (z : ZMod (p ^ r)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ r)).mpr hz
    have halg : (z : S) = algebraMap (ZMod (p ^ r)) S (z : ZMod (p ^ r)) := by
      rw [map_intCast]
    rw [halg, h0, map_zero]
  have hlhs :
      ((Finset.range N).prod fun j => u + (p : S) * ((j : S) * v + q * v)) =
        (Finset.range N).prod fun j => (u + (p : S) * q * v) + ((p * j : ℕ) : S) * v := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  have hrhs :
      ((Finset.range N).prod fun j => u + (p : S) * ((j : S) * v)) =
        (Finset.range N).prod fun j => u + ((p * j : ℕ) : S) * v := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [hlhs, hrhs, hhomog (u + (p : S) * q * v), hhomog u]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single m]
  · simp [Nat.choose_self]
  · intro b hb hbm
    rw [Finset.mem_range] at hb
    set t := m - b
    have ht1 : 1 ≤ t := by omega
    have hrew :
        (GZ.coeff m : S) *
            (u ^ b * ((p : S) * q * v) ^ t * (m.choose b : S)) * v ^ (N - m) =
          ((((p : ℤ) ^ t * (m.choose t : ℤ) * GZ.coeff m : ℤ) : S)) *
            (u ^ b * q ^ t * v ^ (t + (N - m))) := by
      rw [Nat.choose_symm (by omega : b ≤ m)]
      push_cast
      ring
    rw [hrew, hcast0 _ ?_, zero_mul]
    by_cases hmN : m = N
    · subst hmN
      rw [hGZ_top, mul_one]
      by_cases htr : r ≤ t
      · exact dvd_mul_of_dvd_left (by exact_mod_cast pow_dvd_pow p htr) _
      · suffices hnat : p ^ r ∣ p ^ t * N.choose t by exact_mod_cast hnat
        have hfact : Fact p.Prime := ⟨hp⟩
        have hpos : 0 < N.choose t := Nat.choose_pos (by omega)
        have hpos_r : 0 < (N - 1).choose (t - 1) := Nat.choose_pos (by omega)
        have habs : p * t * N.choose t = p ^ r * (N - 1).choose (t - 1) := by
          have hc := Nat.add_one_mul_choose_eq (N - 1) (t - 1)
          rw [show N - 1 + 1 = N by omega, show t - 1 + 1 = t by omega] at hc
          have hpN : p * N = p ^ r := by
            simp only [N]
            rw [← pow_succ', show r - 1 + 1 = r by omega]
          calc
            p * t * N.choose t = p * (N.choose t * t) := by ring
            _ = p * (N * (N - 1).choose (t - 1)) := by rw [← hc]
            _ = p * N * (N - 1).choose (t - 1) := by ring
            _ = p ^ r * (N - 1).choose (t - 1) := by rw [hpN]
        have hvt : padicValNat p t ≤ t - 1 := by
          have hle : p ^ padicValNat p t ≤ t := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have hpow : ∀ n : ℕ, n + 1 ≤ p ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ]
              have hp2 := hp.two_le
              nlinarith
          have := hpow (padicValNat p t)
          omega
        have hmv : 1 + padicValNat p t + padicValNat p (N.choose t) ≥ r := by
          have hfp : Fact p.Prime := ⟨hp⟩
          have hpt_ne : p * t ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
          have hch_ne : N.choose t ≠ 0 := (Nat.choose_pos (by omega : t ≤ N)).ne'
          have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
          have hch1_ne : (N - 1).choose (t - 1) ≠ 0 :=
            (Nat.choose_pos (by omega : t - 1 ≤ N - 1)).ne'
          have h1 : padicValNat p (p * t * N.choose t) =
              padicValNat p (p ^ r * (N - 1).choose (t - 1)) := by rw [habs]
          rw [padicValNat.mul hpt_ne hch_ne,
            padicValNat.mul hp.ne_zero (by omega), padicValNat.self,
            padicValNat.mul hpr_ne hch1_ne, padicValNat.prime_pow] at h1
          · omega
          · exact hp.one_lt
        have hfp : Fact p.Prime := ⟨hp⟩
        have hpt2_ne : p ^ t ≠ 0 := pow_ne_zero t hp.ne_zero
        have hch_ne : N.choose t ≠ 0 := (Nat.choose_pos (by omega : t ≤ N)).ne'
        rw [padicValNat_dvd_iff_le (mul_ne_zero hpt2_ne hch_ne),
          padicValNat.mul hpt2_ne hch_ne, padicValNat.prime_pow]
        omega
    · have hd := prime_pow_dvd_elem_symm_shift hp hr (N - m) (by omega) (by omega)
      rw [show N - (N - m) = m by omega] at hd
      have hpr : ((p ^ r : ℕ) : ℤ) ∣ ((p : ℤ) ^ t * GZ.coeff m) := by
        have hpt : (p : ℤ) ^ t = (p : ℤ) ^ (t - 1) * (p : ℤ) := by
          rw [← pow_succ, show t - 1 + 1 = t by omega]
        rw [hpt, mul_assoc]
        refine dvd_mul_of_dvd_right ?_ _
        rw [show r = (r - 1) + 1 by omega, pow_succ', Nat.cast_mul]
        exact mul_dvd_mul_left (p : ℤ) hd
      have hrw2 : (p : ℤ) ^ t * (m.choose t : ℤ) * GZ.coeff m =
          ((p : ℤ) ^ t * GZ.coeff m) * (m.choose t : ℤ) := by ring
      rw [hrw2]
      exact dvd_mul_of_dvd_left hpr _
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Prime-power denominator periodicity: for every prime `p`, every `r >= 1`, and every `a : Nat`,
`blockDenPoly (p^r) (a + p) = blockDenPoly (p^r) a`, so at most `p` distinct residue-class
denominators occur modulo `p^r`. -/
theorem blockDenPoly_prime_pow_periodic {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (a : ℕ) :
    blockDenPoly (p ^ r) (a + p) = blockDenPoly (p ^ r) a := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [pow_one, blockDenPoly_prime hp (a + p), blockDenPoly_prime hp a]
  · have hr2 : 2 ≤ r := by omega
    have hcoe_inj : ∀ P Q : Polynomial (ZMod (p ^ r)),
        (P : PowerSeries (ZMod (p ^ r))) = (Q : PowerSeries (ZMod (p ^ r))) → P = Q := by
      intro P Q h
      ext n
      have hn := congrArg (PowerSeries.coeff n) h
      simpa [Polynomial.coeff_coe] using hn
    apply hcoe_inj
    set S := PowerSeries (ZMod (p ^ r))
    have hreidx : ∀ F : ZMod (p ^ r) → S,
        ((Finset.Icc 1 (p ^ r)).prod fun k => F (k : ZMod (p ^ r))) =
          (Finset.range p).prod fun b =>
            (Finset.range (p ^ (r - 1))).prod fun j =>
              F ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r))) := by
      intro F
      have hne : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      rw [prod_Icc_one_eq_prod_univ_zmod F, Finset.prod_sigma']
      symm
      refine Finset.prod_bij
        (fun bj _ => ((bj.1 + p * bj.2 : ℕ) : ZMod (p ^ r))) ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro x hx y hy heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
        have hxlt : x.1 + p * x.2 < p ^ r := by
          have h1 : p * (x.2 + 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p (by omega)
          have h2 : p * p ^ (r - 1) = p ^ r := by
            rw [← pow_succ', show r - 1 + 1 = r by omega]
          linarith
        have hylt : y.1 + p * y.2 < p ^ r := by
          have h1 : p * (y.2 + 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p (by omega)
          have h2 : p * p ^ (r - 1) = p ^ r := by
            rw [← pow_succ', show r - 1 + 1 = r by omega]
          linarith
        have hval := congrArg ZMod.val heq
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hval
        have hm1 : (x.1 + p * x.2) % p = x.1 := by
          rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1]
        have hm2 : (y.1 + p * y.2) % p = y.1 := by
          rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy.1]
        have hb : x.1 = y.1 := by rw [← hm1, hval, hm2]
        have hj : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
        cases x
        cases y
        simp only at hb hj
        subst hb
        subst hj
        rfl
      · intro c _
        refine ⟨⟨c.val % p, c.val / p⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          refine ⟨Nat.mod_lt c.val hp.pos, ?_⟩
          apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
          rw [mul_comm, ← pow_succ', show r - 1 + 1 = r by omega]
          exact c.val_lt
        · rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
      · intro bj _
        push_cast
        rfl
    set q : S := PowerSeries.X * Ring.inverse (1 - PowerSeries.X)
    have h1X : (1 - (PowerSeries.X : S)) * Ring.inverse (1 - (PowerSeries.X : S)) = 1 := by
      apply mul_ringInverse_of_coeff_zero_one
      simp
    have hq : q * (1 - (PowerSeries.X : S)) = PowerSeries.X := by
      simp only [q]
      calc
        PowerSeries.X * Ring.inverse (1 - (PowerSeries.X : S)) * (1 - PowerSeries.X)
            = PowerSeries.X * ((1 - PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) := by ring
        _ = PowerSeries.X * 1 := by rw [h1X]
        _ = PowerSeries.X := mul_one _
    set s : ZMod (p ^ r) := (a + 1 : ZMod (p ^ r))
    have hsap : (((a + p : ℕ) : ZMod (p ^ r)) + 1) = s + (p : ZMod (p ^ r)) := by
      simp [s, Nat.cast_add]
      ring
    unfold blockDenPoly
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      poly_coe_prod, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C, hsap]
    congr 1
    · rw [hreidx (fun c => 1 + PowerSeries.C c * PowerSeries.X +
            PowerSeries.C (s + (p : ZMod (p ^ r)) - c) * PowerSeries.X ^ 2),
        hreidx (fun c => 1 + PowerSeries.C c * PowerSeries.X +
            PowerSeries.C (s - c) * PowerSeries.X ^ 2)]
      apply Finset.prod_congr rfl
      intro b _
      set ub : S := 1 + PowerSeries.C (b : ZMod (p ^ r)) * PowerSeries.X +
        PowerSeries.C (s - (b : ZMod (p ^ r))) * PowerSeries.X ^ 2
      set v1 : S := PowerSeries.X * (1 - PowerSeries.X)
      have hqv1 : q * v1 = PowerSeries.X ^ 2 := by
        calc
          q * (PowerSeries.X * (1 - PowerSeries.X)) =
            PowerSeries.X * (q * (1 - PowerSeries.X)) := by
            ring
          _ = PowerSeries.X ^ 2 := by rw [hq, sq]
      have hl :
          ((Finset.range (p ^ (r - 1))).prod fun j =>
            (1 : S) + PowerSeries.C ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r))) *
              PowerSeries.X +
            PowerSeries.C (s + (p : ZMod (p ^ r)) -
              ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r)))) *
              PowerSeries.X ^ 2) =
          (Finset.range (p ^ (r - 1))).prod fun j =>
            ub + (p : S) * ((j : S) * v1 + q * v1) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [hqv1]
        simp only [ub, v1, map_add, map_sub, map_mul, map_natCast]
        ring
      have hr' :
          ((Finset.range (p ^ (r - 1))).prod fun j =>
            (1 : S) + PowerSeries.C ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r))) *
              PowerSeries.X +
            PowerSeries.C (s - ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r)))) *
              PowerSeries.X ^ 2) =
          (Finset.range (p ^ (r - 1))).prod fun j =>
            ub + (p : S) * ((j : S) * v1) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [ub, v1, map_add, map_sub, map_mul, map_natCast]
        ring
      rw [hl, hr']
      exact prod_prime_shift_invariant hp hr2 ub v1 q
    · congr 1
      rw [hreidx (fun c => PowerSeries.C c +
            PowerSeries.C (s + (p : ZMod (p ^ r)) - c) * PowerSeries.X),
        hreidx (fun c => PowerSeries.C c + PowerSeries.C (s - c) * PowerSeries.X)]
      apply Finset.prod_congr rfl
      intro b _
      set ub : S := PowerSeries.C (b : ZMod (p ^ r)) +
        PowerSeries.C (s - (b : ZMod (p ^ r))) * PowerSeries.X
      set v2 : S := 1 - PowerSeries.X
      have hl :
          ((Finset.range (p ^ (r - 1))).prod fun j =>
            PowerSeries.C ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r))) +
            PowerSeries.C (s + (p : ZMod (p ^ r)) -
              ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r)))) *
              PowerSeries.X) =
          (Finset.range (p ^ (r - 1))).prod fun j =>
            ub + (p : S) * ((j : S) * v2 + q * v2) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [show q * v2 = PowerSeries.X from hq]
        simp only [ub, v2, map_add, map_sub, map_mul, map_natCast]
        ring
      have hr' :
          ((Finset.range (p ^ (r - 1))).prod fun j =>
            PowerSeries.C ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r))) +
            PowerSeries.C (s - ((b : ZMod (p ^ r)) + (p : ZMod (p ^ r)) * (j : ZMod (p ^ r)))) *
              PowerSeries.X) =
          (Finset.range (p ^ (r - 1))).prod fun j =>
            ub + (p : S) * ((j : S) * v2) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [ub, v2, map_add, map_sub, map_mul, map_natCast]
        ring
      rw [hl, hr']
      exact prod_prime_shift_invariant hp hr2 ub v2 q

private lemma isPeriodicModFrom_of_one_sub_X_pow_mul_eq_poly {m T : ℕ} (hT : 1 ≤ T)
    {W : Polynomial (ZMod m)}
    (h : ((1 - Polynomial.X ^ T : Polynomial (ZMod m)) : PowerSeries (ZMod m)) * ogfMod m =
      (W : PowerSeries (ZMod m)))
    {n0 : ℕ} (hn0 : ∀ k : ℕ, n0 + T ≤ k → W.coeff k = 0) :
    IsPeriodicModFrom m T n0 := by
  intro n hn
  rw [int_modEq_iff_zmod_eq]
  have hc := congrArg (PowerSeries.coeff (n + T)) h
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, sub_mul,
    one_mul, map_sub, coeff_ogfMod, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    show n + T - T = n by omega, coeff_ogfMod, Polynomial.coeff_coe, hn0 (n + T) (by omega)] at hc
  have _ := hT
  exact sub_eq_zero.mp hc

private lemma prime_pow_frobenius_dvd {p r T : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hdvd : primeDenPoly p ∣ (Polynomial.X ^ T - 1)) :
    primeDenLiftPoly p (p ^ r) ^ (r * p ^ (r - 1)) ∣
      (1 - (Polynomial.X : Polynomial (ZMod (p ^ r))) ^ (T * p ^ (3 * r - 2))) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  set V : Polynomial (ZMod (p ^ r)) := primeDenLiftPoly p (p ^ r)
  set K := r * p ^ (r - 1)
  set t := 3 * r - 2
  rcases hdvd with ⟨A0, hA0⟩
  let A : Polynomial (ZMod (p ^ r)) :=
    A0.support.sum fun n => Polynomial.monomial n ((A0.coeff n).val : ZMod (p ^ r))
  have hmapA :
      Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)) A = A0 := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hmem : n ∈ A0.support
    · rw [Finset.sum_eq_single n (fun b _ hbn => if_neg hbn) (fun hn => absurd hmem hn),
        if_pos rfl, map_natCast, ZMod.natCast_zmod_val]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun hbn : b = n => hmem (hbn ▸ hb))), map_zero]
      exact (Polynomial.notMem_support_iff.mp hmem).symm
  have hmap_eq :
      Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p))
          ((Polynomial.X : Polynomial (ZMod (p ^ r))) ^ T - 1) =
        Polynomial.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)) (V * A) := by
    simp [V, primeDenLiftPoly, primeDenPoly, Polynomial.map_sum, hmapA, hA0]
  rcases dvd_poly_sub_of_map_zmod_eq hp hr hmap_eq with ⟨B, hB⟩
  set U : Polynomial (ZMod (p ^ r)) := V * A - (p : Polynomial (ZMod (p ^ r))) * B
  have hXT : (Polynomial.X : Polynomial (ZMod (p ^ r))) ^ T = 1 + U := by
    have _ := hT
    linear_combination hB
  suffices hpos : V ^ K ∣ ((Polynomial.X : Polynomial (ZMod (p ^ r))) ^ (T * p ^ t) - 1) by
    rcases hpos with ⟨Q, hQ⟩
    refine ⟨-Q, ?_⟩
    linear_combination -hQ
  have hxmul : (Polynomial.X : Polynomial (ZMod (p ^ r))) ^ (T * p ^ t) =
      (Polynomial.X ^ T) ^ p ^ t := pow_mul _ _ _
  rw [hxmul, hXT, add_comm (1 : Polynomial (ZMod (p ^ r))) U, add_pow]
  have hsplit :
      ((Finset.range (p ^ t + 1)).sum fun j =>
        U ^ j * (1 : Polynomial (ZMod (p ^ r))) ^ (p ^ t - j) * ((p ^ t).choose j : _)) - 1 =
      (Finset.Icc 1 (p ^ t)).sum fun j => ((p ^ t).choose j : _) * U ^ j := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j1 _ j2 _ h
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      ring
  rw [hsplit]
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hUj : U ^ j = (Finset.range (j + 1)).sum fun i =>
      (V * A) ^ i * (-(p : Polynomial (ZMod (p ^ r))) * B) ^ (j - i) * (j.choose i : _) := by
    simp only [U, sub_eq_add_neg, neg_mul]
    rw [add_pow]
  rw [hUj, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hiK : K ≤ i
  · rw [mul_pow]
    have hdV : V ^ K ∣ V ^ i := pow_dvd_pow V hiK
    rcases hdV with ⟨V', hV'⟩
    refine ⟨((p ^ t).choose j : _) * (V' * A ^ i * (-(p : _) * B) ^ (j - i) * (j.choose i : _)),
      ?_⟩
    rw [hV']
    ring
  · -- Show p^r | choose(p^t, j) * p^(j - i), so this summand is 0 in (ZMod (p^r))[x]!
    suffices hzero : p ^ r ∣ (p ^ t).choose j * p ^ (j - i) by
      have hrew :
          (((p ^ t).choose j : Polynomial (ZMod (p ^ r)))) *
            ((V * A) ^ i * (-(p : Polynomial (ZMod (p ^ r))) * B) ^ (j - i) * (j.choose i : _)) =
          ((((p ^ t).choose j * p ^ (j - i) : ℕ) : Polynomial (ZMod (p ^ r)))) *
            ((V * A) ^ i * (-B) ^ (j - i) * (j.choose i : _)) := by
        rw [show -(p : Polynomial (ZMod (p ^ r))) * B = (p : _) * (-B) by ring, mul_pow]
        push_cast
        ring
      rw [hrew]
      have h0 : (((p ^ t).choose j * p ^ (j - i) : ℕ) : ZMod (p ^ r)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hzero
      have h0p : (((p ^ t).choose j * p ^ (j - i) : ℕ) : Polynomial (ZMod (p ^ r))) = 0 := by
        rw [← Polynomial.C_eq_natCast, h0, map_zero]
      rw [h0p, zero_mul]
      exact dvd_zero _
    by_cases hjr : r ≤ j - i
    · exact dvd_mul_of_dvd_right (pow_dvd_pow p hjr) _
    · have hjbound : j < p ^ (2 * r - 1) := by
        have hjle : j ≤ r * p ^ (r - 1) + r - 2 := by omega
        have hlt : ∀ n : ℕ, 1 ≤ n → n * p ^ (n - 1) + n ≤ p ^ (2 * n - 1) + 1 := by
          intro n hn
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
          induction m with
          | zero =>
            have := hp.two_le
            simp only [zero_add, Nat.sub_self, pow_zero, mul_one, show 2 * 1 - 1 = 1 by omega,
              pow_one]
            omega
          | succ m ihm =>
            rcases m with _ | t
            · simp only [zero_add, show 2 - 1 = 1 by omega, pow_one,
                show 2 * 2 - 1 = 3 by omega]
              have hp2 : 2 ≤ p := hp.two_le
              have hp4 : 4 ≤ p ^ 2 := by nlinarith
              have hpp : 2 * 4 ≤ p * p ^ 2 := Nat.mul_le_mul hp2 hp4
              have hcube : p ^ 3 = p * p ^ 2 := by ring
              nlinarith
            · have h1 := ihm (by omega)
              have hexp : 2 * (t + 1 + 1 + 1) - 1 = (2 * (t + 1 + 1) - 1) + 2 := by omega
              rw [hexp, pow_add]
              have hp_ge : 2 ≤ p := hp.two_le
              have hp2 : 4 ≤ p ^ 2 := by nlinarith
              have hpm1 : p ^ (t + 1 + 1 + 1 - 1) = p * p ^ (t + 1) := by
                simp only [Nat.add_sub_cancel, pow_succ']
              have hprev : p ^ (t + 1 + 1 - 1) = p ^ (t + 1) := by simp
              rw [hprev] at h1
              rw [hpm1]
              have hprod :
                  (t + 1 + 1 + 1) * (p * p ^ (t + 1)) ≤
                    p ^ 2 * ((t + 1 + 1) * p ^ (t + 1)) := by
                have hc : t + 1 + 1 + 1 ≤ p * (t + 1 + 1) := by nlinarith
                calc
                  (t + 1 + 1 + 1) * (p * p ^ (t + 1)) ≤
                      (p * (t + 1 + 1)) * (p * p ^ (t + 1)) := Nat.mul_le_mul_right _ hc
                  _ = p ^ 2 * ((t + 1 + 1) * p ^ (t + 1)) := by ring
              have ha2 :
                  p ^ 2 * ((t + 1 + 1) * p ^ (t + 1)) + p ^ 2 * (t + 1 + 1) ≤
                    p ^ (2 * (t + 1 + 1) - 1) * p ^ 2 + p ^ 2 := by
                have hh := Nat.mul_le_mul_left (p ^ 2) h1
                linarith
              have hlin : t + 1 + 1 + 1 + p ^ 2 ≤ p ^ 2 * (t + 1 + 1) + 1 := by nlinarith
              linarith
        have hh := hlt r hr
        omega
      have hvj : padicValNat p j ≤ 2 * r - 2 := by
        have hle : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
        have hlt : p ^ padicValNat p j < p ^ (2 * r - 1) := lt_of_le_of_lt hle hjbound
        have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
        omega
      have hpos_ch : 0 < (p ^ t).choose j := Nat.choose_pos hj.2
      have hpos_r : 0 < (p ^ t - 1).choose (j - 1) := Nat.choose_pos (by omega)
      have habs : j * (p ^ t).choose j = p ^ t * (p ^ t - 1).choose (j - 1) := by
        have hc := Nat.add_one_mul_choose_eq (p ^ t - 1) (j - 1)
        have hpt : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
        rw [show p ^ t - 1 + 1 = p ^ t by omega, show j - 1 + 1 = j by omega] at hc
        linarith
      have hvc : t - padicValNat p j ≤ padicValNat p ((p ^ t).choose j) := by
        have h1 : padicValNat p (j * (p ^ t).choose j) =
            padicValNat p (p ^ t * (p ^ t - 1).choose (j - 1)) := by rw [habs]
        have hpt_ne : p ^ t ≠ 0 := pow_ne_zero t hp.ne_zero
        rw [padicValNat.mul (by omega) hpos_ch.ne',
          padicValNat.mul hpt_ne hpos_r.ne', padicValNat.prime_pow] at h1
        omega
      have hr_le : r ≤ t - padicValNat p j := by omega
      exact dvd_mul_of_dvd_left
        ((padicValNat_dvd_iff_le hpos_ch.ne').mpr (hr_le.trans hvc)) _

/-- Explicit prime-power period lifting: for every prime `p`, every `r >= 1`, and every `T >= 1`
with `primeDenPoly p | (x^T - 1)` in `(ZMod p)[x]`, the sequence `(a(n) mod p^r)_{n >= 0}` is
ultimately periodic with explicit period `T * p^(3*r - 2)`. -/
theorem seqA_mod_prime_pow_explicit_period {p r T : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hdvd : primeDenPoly p ∣ (Polynomial.X ^ T - 1)) :
    ∃ N : ℕ, IsPeriodicModFrom (p ^ r) (T * p ^ (3 * r - 2)) N := by
  rcases ogfMod_prime_pow_rational hp hr with ⟨Q, hQ⟩
  rcases prime_pow_frobenius_dvd hp hr hT hdvd with ⟨M, hM⟩
  set P := T * p ^ (3 * r - 2)
  have hP : 1 ≤ P := Nat.mul_pos hT (Nat.pow_pos hp.pos)
  set W : Polynomial (ZMod (p ^ r)) := M * Q
  have hmul :
      ((1 - Polynomial.X ^ P : Polynomial (ZMod (p ^ r))) : PowerSeries (ZMod (p ^ r))) *
        ogfMod (p ^ r) =
      (W : PowerSeries (ZMod (p ^ r))) := by
    rw [hM, Polynomial.coe_mul]
    set Dp : PowerSeries (ZMod (p ^ r)) :=
      ((primeDenLiftPoly p (p ^ r) ^ (r * p ^ (r - 1)) : Polynomial (ZMod (p ^ r))) :
        PowerSeries (ZMod (p ^ r)))
    calc
      Dp * (M : PowerSeries (ZMod (p ^ r))) * ogfMod (p ^ r)
          = (M : PowerSeries (ZMod (p ^ r))) * (Dp * ogfMod (p ^ r)) := by ring
      _ = (M : PowerSeries (ZMod (p ^ r))) * (Q : PowerSeries (ZMod (p ^ r))) := by rw [hQ]
      _ = (W : PowerSeries (ZMod (p ^ r))) := by simp [W, Polynomial.coe_mul]
  refine ⟨W.natDegree + 1, isPeriodicModFrom_of_one_sub_X_pow_mul_eq_poly hP hmul ?_⟩
  intro k hk
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Explicit `2`-adic periodicity for all powers `2^r` (`r >= 1`): `(a(n) mod 2^r)_{n >= 0}` is
ultimately periodic with period `3 * 2^(3*r - 2)`. -/
theorem seqA_mod_two_pow_periodic {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, IsPeriodicModFrom (2 ^ r) (3 * 2 ^ (3 * r - 2)) N := by
  apply seqA_mod_prime_pow_explicit_period Nat.prime_two hr (by norm_num)
  refine ⟨Polynomial.X - 1, ?_⟩
  unfold primeDenPoly
  have hicc : Finset.Icc (2 - 1) (2 * 2 - 2) = {1, 2} := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hicc, Finset.sum_pair (by norm_num)]
  have hchar : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [show (2 : Polynomial (ZMod 2)) = ((2 : ℕ) : Polynomial (ZMod 2)) by norm_num,
      ← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
  refine (show (1 - (Polynomial.X ^ 1 + Polynomial.X ^ 2)) * (Polynomial.X - 1) =
      (Polynomial.X : Polynomial (ZMod 2)) ^ 3 - 1 from ?_).symm
  linear_combination (Polynomial.X - Polynomial.X ^ 3) * hchar

private lemma primeDenPoly_dvd_X_pow_sub_one {p : ℕ} (hp : p.Prime) :
    ∃ T : ℕ, 1 ≤ T ∧ primeDenPoly p ∣ (Polynomial.X ^ T - 1) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  set V := primeDenPoly p
  have hp2 : 2 ≤ p := hp.two_le
  set d := 2 * p - 2
  have hd : 2 ≤ d := by omega
  have hVdeg : V.natDegree = d := by
    unfold V primeDenPoly
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega), zero_sub, neg_eq_zero,
        Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega), zero_sub,
        Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · simp
      · intro j _ hjd
        rw [Polynomial.coeff_X_pow, if_neg hjd.symm]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  have hVmon : (-V).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_neg, hVdeg,
      Polynomial.coeff_neg]
    unfold V primeDenPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega), zero_sub, neg_neg,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · simp
    · intro j _ hjd
      rw [Polynomial.coeff_X_pow, if_neg hjd.symm]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  let rem : ℕ → Fin d → ZMod p := fun k i => ((Polynomial.X ^ k) %ₘ (-V)).coeff i.1
  have hcard : Fintype.card (Fin d → ZMod p) < (Finset.range (p ^ d + 1)).card := by
    simp [ZMod.card p]
  obtain ⟨k1, hk1, k2, hk2, hne, hrem⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => Finset.mem_univ (rem k))
  have hpoly_eq : (Polynomial.X ^ k1) %ₘ (-V) = (Polynomial.X ^ k2) %ₘ (-V) := by
    ext m
    by_cases hmd : m < d
    · exact congrFun hrem ⟨m, hmd⟩
    · have hlt1 := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k1) hVmon
      have hlt2 := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k2) hVmon
      have hdV : (-V).degree = (d : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hVmon.ne_zero, Polynomial.natDegree_neg, hVdeg]
      rw [hdV] at hlt1 hlt2
      have z1 : ((Polynomial.X ^ k1) %ₘ (-V)).coeff m = 0 := by
        by_cases h0 : (Polynomial.X ^ k1) %ₘ (-V) = 0
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree h0] at hlt1
          have : ((Polynomial.X ^ k1) %ₘ (-V)).natDegree < d := WithBot.coe_lt_coe.mp hlt1
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have z2 : ((Polynomial.X ^ k2) %ₘ (-V)).coeff m = 0 := by
        by_cases h0 : (Polynomial.X ^ k2) %ₘ (-V) = 0
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree h0] at hlt2
          have : ((Polynomial.X ^ k2) %ₘ (-V)).natDegree < d := WithBot.coe_lt_coe.mp hlt2
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [z1, z2]
  have hex : ∃ a T : ℕ, 1 ≤ T ∧ V ∣ Polynomial.X ^ a * (Polynomial.X ^ T - 1) := by
    have hdvd_diff : ∀ a b : ℕ, a < b →
        (Polynomial.X ^ a) %ₘ (-V) = (Polynomial.X ^ b) %ₘ (-V) →
        V ∣ Polynomial.X ^ a * (Polynomial.X ^ (b - a) - 1) := by
      intro a b hab heq
      have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ a) (-V)
      have h2 := Polynomial.modByMonic_add_div (Polynomial.X ^ b) (-V)
      refine ⟨(Polynomial.X ^ a) /ₘ (-V) - (Polynomial.X ^ b) /ₘ (-V), ?_⟩
      have hmul : Polynomial.X ^ a * ((Polynomial.X : Polynomial (ZMod p)) ^ (b - a) - 1) =
          Polynomial.X ^ b - Polynomial.X ^ a := by
        rw [mul_sub, mul_one, ← pow_add, show a + (b - a) = b by omega]
      rw [hmul]
      linear_combination -h2 + h1 - heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨k1, k2 - k1, by omega, hdvd_diff k1 k2 hlt hpoly_eq⟩
    · exact ⟨k2, k1 - k2, by omega, hdvd_diff k2 k1 hgt hpoly_eq.symm⟩
  rcases hex with ⟨a, T, hT, hdvd_a⟩
  refine ⟨T, hT, ?_⟩
  have hV0 : V.coeff 0 = 1 := by
    unfold V primeDenPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_pos rfl, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero, sub_zero]
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  have hcancel : ∀ k : ℕ, V ∣ Polynomial.X ^ k * (Polynomial.X ^ T - 1) →
      V ∣ (Polynomial.X ^ T - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rcases hk with ⟨Q, hQ⟩
      have hc0 := congrArg (fun f => Polynomial.coeff f 0) hQ
      rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero, mul_comm V Q, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one, hV0, mul_one] at hc0
      have hQX : ∃ Q' : Polynomial (ZMod p), Q = Polynomial.X * Q' :=
        ⟨Q /ₘ Polynomial.X, by
          have h := (Polynomial.modByMonic_add_div Q Polynomial.X).symm
          have hmod : Q %ₘ Polynomial.X = 0 := by
            rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero, ← hc0, map_zero]
          rw [hmod, zero_add] at h
          exact h⟩
      rcases hQX with ⟨Q', rfl⟩
      refine ⟨Q', ?_⟩
      apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (ZMod p)) ≠ 0)
      calc
        Polynomial.X * (Polynomial.X ^ k * (Polynomial.X ^ T - 1))
            = Polynomial.X ^ (k + 1) * (Polynomial.X ^ T - 1) := by rw [pow_succ']; ring
        _ = V * (Polynomial.X * Q') := hQ
        _ = Polynomial.X * (V * Q') := by ring
  exact hcancel a hdvd_a

/-- Universal ultimate periodicity across all moduli: for every positive integer `m >= 1`, there
exist a positive period `T >= 1` and a threshold `N >= 0` such that
`a(n + T) == a(n) (mod m)` for every `n >= N`. -/
theorem seqA_mod_all_ultimately_periodic {m : ℕ} (hm : 1 ≤ m) :
    ∃ T N : ℕ, 1 ≤ T ∧ IsPeriodicModFrom m T N := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, 0, le_rfl, fun _ _ => Int.modEq_one⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hfact : Fact p.Prime := ⟨hp⟩
      set r := padicValNat p m
      have hr : 1 ≤ r :=
        one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd m)
      have hdvd : p ^ r ∣ m := pow_padicValNat_dvd
      set q := m / p ^ r
      have hmq : m = p ^ r * q := (Nat.mul_div_cancel' hdvd).symm
      have hpr_pos : 0 < p ^ r := Nat.pow_pos hp.pos
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, mul_zero] at hmq
        omega
      have hcop : Nat.Coprime (p ^ r) q := by
        apply Nat.Coprime.pow_left r
        rw [hp.coprime_iff_not_dvd]
        intro hpq
        have hpr1 : p ^ (r + 1) ∣ m := by
          rcases hpq with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          rw [hmq, hu, pow_succ]
          ring
        exact ((padicValNat_dvd_iff_le (by omega)).mp hpr1).not_gt (Nat.lt_succ_self r)
      rcases primeDenPoly_dvd_X_pow_sub_one hp with ⟨Tp, hTp, hTdvd⟩
      rcases seqA_mod_prime_pow_explicit_period hp hr hTp hTdvd with ⟨N1, hper1⟩
      set T1 := Tp * p ^ (3 * r - 2)
      have hT1 : 1 ≤ T1 := Nat.mul_pos hTp (Nat.pow_pos hp.pos)
      by_cases hq1 : q = 1
      · rw [hmq, hq1, mul_one]
        exact ⟨T1, N1, hT1, hper1⟩
      · have hq_lt : q < m := by
          have hpr_gt : 1 < p ^ r := Nat.one_lt_pow (by omega) hp.one_lt
          rw [hmq]
          nlinarith
        rcases ih q hq_lt hq_pos with ⟨T2, N2, hT2, hper2⟩
        have hiter : ∀ {k P M : ℕ}, IsPeriodicModFrom k P M →
            ∀ c : ℕ, IsPeriodicModFrom k (P * c) M := by
          intro k P M hper c
          induction c with
          | zero =>
            intro n _
            simp [Int.ModEq.refl]
          | succ c ihc =>
            intro n hn
            rw [Nat.mul_succ, ← add_assoc]
            exact (hper (n + P * c) (by omega)).trans (ihc n hn)
        set T := Nat.lcm T1 T2
        have hT : 1 ≤ T := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        rcases Nat.dvd_lcm_left T1 T2 with ⟨c1, hc1⟩
        rcases Nat.dvd_lcm_right T1 T2 with ⟨c2, hc2⟩
        refine ⟨T, max N1 N2, hT, ?_⟩
        intro n hn
        have h1 : seqA (n + T) ≡ seqA n [ZMOD ((p ^ r : ℕ) : ℤ)] := by
          dsimp only [T]; rw [hc1]
          exact hiter hper1 c1 n (le_trans (le_max_left _ _) hn)
        have h2 : seqA (n + T) ≡ seqA n [ZMOD (q : ℤ)] := by
          dsimp only [T]; rw [hc2]
          exact hiter hper2 c2 n (le_trans (le_max_right _ _) hn)
        rw [hmq, Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hcop)]
        exact ⟨h1, h2⟩

/-! ## Section 4: Hanna's parametric identities, quadratic pairing, and tree row polynomials -/

private lemma paramSeries_telescope {R : Type*} [CommRing R] (u v : ℕ → R)
    (W : PowerSeries R) (H : ℕ → PowerSeries R)
    (hstep : ∀ j : ℕ,
      H j * paramTerm R u v j - H (j + 1) * paramTerm R u v (j + 1) =
        W * paramTerm R u v j) :
    W * paramSeries R u v = H 0 := by
  ext n
  have hmul :
      PowerSeries.coeff n (W * paramSeries R u v) =
        PowerSeries.coeff n (W * (Finset.range (n + 1)).sum (paramTerm R u v)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_paramSeries_eq_sum u v (by omega : ab.2 < n + 1)]
  rw [hmul, Finset.mul_sum]
  have htel : ∀ M : ℕ,
      ((Finset.range M).sum fun j => W * paramTerm R u v j) =
        H 0 * paramTerm R u v 0 - H M * paramTerm R u v M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ← hstep M]
      ring
  have hp0 : paramTerm R u v 0 = 1 := by simp [paramTerm]
  have hzero : PowerSeries.coeff n (H (n + 1) * paramTerm R u v (n + 1)) = 0 := by
    set Pprod := (Finset.Icc 1 (n + 1)).prod fun k =>
      (PowerSeries.C (u k) + PowerSeries.C (v k) * PowerSeries.X) *
        Ring.inverse
          (1 + PowerSeries.C (u k) * PowerSeries.X + PowerSeries.C (v k) * PowerSeries.X ^ 2)
    change PowerSeries.coeff n (H (n + 1) * (PowerSeries.X ^ (n + 1) * Pprod)) = 0
    have hcomm : H (n + 1) * (PowerSeries.X ^ (n + 1) * Pprod) =
        PowerSeries.X ^ (n + 1) * (H (n + 1) * Pprod) := by ring
    rw [hcomm]
    exact coeff_of_X_pow_mul_lt (Nat.lt_succ_self n) _
  rw [htel (n + 1), hp0, mul_one, map_sub, hzero, sub_zero]

private lemma paramTerm_succ {R : Type*} [CommRing R] (u v : ℕ → R) (j : ℕ) :
    paramTerm R u v (j + 1) =
      paramTerm R u v j * PowerSeries.X * ratFac R (u (j + 1)) (v (j + 1)) := by
  unfold paramTerm ratFac linNum quadDen
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1), pow_succ]
  ring

/-- Hanna's first comparison identity: over any commutative ring `R` and for any `b : R`,
`sum_{n >= 0} x^n * prod_{k=1..n} (b + k*x) / (1 + b*x + k*x^2) = (1 + b*x) / (1 - x^2)`. -/
theorem hanna_identity_one {R : Type*} [CommRing R] (b : R) :
    (1 - PowerSeries.X ^ 2) * paramSeries R (fun _ => b) (fun k => (k : R)) =
        1 + PowerSeries.C b * PowerSeries.X ∧
      paramSeries R (fun _ => b) (fun k => (k : R)) =
        (1 + PowerSeries.C b * PowerSeries.X) * Ring.inverse (1 - PowerSeries.X ^ 2) := by
  have h1 :
      (1 - PowerSeries.X ^ 2) * paramSeries R (fun _ => b) (fun k => (k : R)) =
        1 + PowerSeries.C b * PowerSeries.X := by
    have h := paramSeries_telescope (fun _ => b) (fun k => (k : R))
      (1 - PowerSeries.X ^ 2)
      (fun j => 1 + PowerSeries.C b * PowerSeries.X + PowerSeries.C (j : R) * PowerSeries.X ^ 2)
      ?_
    · simpa using h
    · intro j
      rw [paramTerm_succ]
      have hqf := quadDen_mul_ratFac (R := R) b ((j + 1 : ℕ) : R)
      unfold quadDen linNum at hqf
      calc
        (1 + PowerSeries.C b * PowerSeries.X + PowerSeries.C (j : R) * PowerSeries.X ^ 2) *
              paramTerm R (fun _ => b) (fun k => (k : R)) j -
            (1 + PowerSeries.C b * PowerSeries.X +
                PowerSeries.C ((j + 1 : ℕ) : R) * PowerSeries.X ^ 2) *
              (paramTerm R (fun _ => b) (fun k => (k : R)) j * PowerSeries.X *
                ratFac R b ((j + 1 : ℕ) : R))
            = (1 + PowerSeries.C b * PowerSeries.X + PowerSeries.C (j : R) * PowerSeries.X ^ 2) *
                paramTerm R (fun _ => b) (fun k => (k : R)) j -
              paramTerm R (fun _ => b) (fun k => (k : R)) j * PowerSeries.X *
                ((1 + PowerSeries.C b * PowerSeries.X +
                    PowerSeries.C ((j + 1 : ℕ) : R) * PowerSeries.X ^ 2) *
                  ratFac R b ((j + 1 : ℕ) : R)) := by ring
        _ = (1 - PowerSeries.X ^ 2) * paramTerm R (fun _ => b) (fun k => (k : R)) j := by
              rw [hqf, Nat.cast_succ, map_add, map_one]
              ring
  refine ⟨h1, ?_⟩
  have hu : PowerSeries.coeff 0 (1 - (PowerSeries.X : PowerSeries R) ^ 2) = 1 := by simp
  apply eq_of_mul_left_coeff_zero_one hu
  rw [h1]
  calc
    1 + PowerSeries.C b * PowerSeries.X
        = (1 + PowerSeries.C b * PowerSeries.X) *
            ((1 - PowerSeries.X ^ 2) * Ring.inverse (1 - PowerSeries.X ^ 2)) := by
          rw [mul_ringInverse_of_coeff_zero_one hu, mul_one]
    _ = (1 - PowerSeries.X ^ 2) *
          ((1 + PowerSeries.C b * PowerSeries.X) * Ring.inverse (1 - PowerSeries.X ^ 2)) := by
          ring

/-- Hanna's second comparison identity: over any commutative ring `R` and for any `c : R`,
`sum_{n >= 0} x^n * prod_{k=1..n} (k + c*x) / (1 + k*x + c*x^2) = (1 + c*x^2) / (1 - x)`. -/
theorem hanna_identity_two {R : Type*} [CommRing R] (c : R) :
    (1 - PowerSeries.X) * paramSeries R (fun k => (k : R)) (fun _ => c) =
        1 + PowerSeries.C c * PowerSeries.X ^ 2 ∧
      paramSeries R (fun k => (k : R)) (fun _ => c) =
        (1 + PowerSeries.C c * PowerSeries.X ^ 2) * Ring.inverse (1 - PowerSeries.X) := by
  have h1 :
      (1 - PowerSeries.X) * paramSeries R (fun k => (k : R)) (fun _ => c) =
        1 + PowerSeries.C c * PowerSeries.X ^ 2 := by
    have h := paramSeries_telescope (fun k => (k : R)) (fun _ => c)
      (1 - PowerSeries.X)
      (fun j => 1 + PowerSeries.C (j : R) * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2)
      ?_
    · simpa using h
    · intro j
      rw [paramTerm_succ]
      have hqf := quadDen_mul_ratFac (R := R) ((j + 1 : ℕ) : R) c
      unfold quadDen linNum at hqf
      calc
        (1 + PowerSeries.C (j : R) * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) *
              paramTerm R (fun k => (k : R)) (fun _ => c) j -
            (1 + PowerSeries.C ((j + 1 : ℕ) : R) * PowerSeries.X +
                PowerSeries.C c * PowerSeries.X ^ 2) *
              (paramTerm R (fun k => (k : R)) (fun _ => c) j * PowerSeries.X *
                ratFac R ((j + 1 : ℕ) : R) c)
            = (1 + PowerSeries.C (j : R) * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) *
                paramTerm R (fun k => (k : R)) (fun _ => c) j -
              paramTerm R (fun k => (k : R)) (fun _ => c) j * PowerSeries.X *
                ((1 + PowerSeries.C ((j + 1 : ℕ) : R) * PowerSeries.X +
                    PowerSeries.C c * PowerSeries.X ^ 2) *
                  ratFac R ((j + 1 : ℕ) : R) c) := by ring
        _ = (1 - PowerSeries.X) * paramTerm R (fun k => (k : R)) (fun _ => c) j := by
              rw [hqf, Nat.cast_succ, map_add, map_one]
              ring
  refine ⟨h1, ?_⟩
  have hu : PowerSeries.coeff 0 (1 - (PowerSeries.X : PowerSeries R)) = 1 := by simp
  apply eq_of_mul_left_coeff_zero_one hu
  rw [h1]
  calc
    1 + PowerSeries.C c * PowerSeries.X ^ 2
        = (1 + PowerSeries.C c * PowerSeries.X ^ 2) *
            ((1 - PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) := by
          rw [mul_ringInverse_of_coeff_zero_one hu, mul_one]
    _ = (1 - PowerSeries.X) *
          ((1 + PowerSeries.C c * PowerSeries.X ^ 2) * Ring.inverse (1 - PowerSeries.X)) := by
          ring

/-- Hanna's third comparison identity: over any commutative ring `R` and for any `b, c : R`,
`sum_{n >= 0} x^n * prod_{k=1..n} (b*k + c*k*x) / (1 + b*k*x + c*k*x^2) = 1 / (1 - b*x - c*x^2)`.
-/
theorem hanna_identity_three {R : Type*} [CommRing R] (b c : R) :
    (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) *
        paramSeries R (fun k => b * (k : R)) (fun k => c * (k : R)) = 1 ∧
      paramSeries R (fun k => b * (k : R)) (fun k => c * (k : R)) =
        Ring.inverse
          (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) := by
  have h1 :
      (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) *
        paramSeries R (fun k => b * (k : R)) (fun k => c * (k : R)) = 1 := by
    have h := paramSeries_telescope (fun k => b * (k : R)) (fun k => c * (k : R))
      (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2)
      (fun j =>
        1 + PowerSeries.C (b * (j : R)) * PowerSeries.X +
          PowerSeries.C (c * (j : R)) * PowerSeries.X ^ 2)
      ?_
    · simpa using h
    · intro j
      rw [paramTerm_succ]
      have hqf := quadDen_mul_ratFac (R := R) (b * ((j + 1 : ℕ) : R)) (c * ((j + 1 : ℕ) : R))
      unfold quadDen linNum at hqf
      calc
        (1 + PowerSeries.C (b * (j : R)) * PowerSeries.X +
              PowerSeries.C (c * (j : R)) * PowerSeries.X ^ 2) *
              paramTerm R (fun k => b * (k : R)) (fun k => c * (k : R)) j -
            (1 + PowerSeries.C (b * ((j + 1 : ℕ) : R)) * PowerSeries.X +
                PowerSeries.C (c * ((j + 1 : ℕ) : R)) * PowerSeries.X ^ 2) *
              (paramTerm R (fun k => b * (k : R)) (fun k => c * (k : R)) j * PowerSeries.X *
                ratFac R (b * ((j + 1 : ℕ) : R)) (c * ((j + 1 : ℕ) : R)))
            = (1 + PowerSeries.C (b * (j : R)) * PowerSeries.X +
                  PowerSeries.C (c * (j : R)) * PowerSeries.X ^ 2) *
                paramTerm R (fun k => b * (k : R)) (fun k => c * (k : R)) j -
              paramTerm R (fun k => b * (k : R)) (fun k => c * (k : R)) j * PowerSeries.X *
                ((1 + PowerSeries.C (b * ((j + 1 : ℕ) : R)) * PowerSeries.X +
                    PowerSeries.C (c * ((j + 1 : ℕ) : R)) * PowerSeries.X ^ 2) *
                  ratFac R (b * ((j + 1 : ℕ) : R)) (c * ((j + 1 : ℕ) : R))) := by ring
        _ = (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) *
              paramTerm R (fun k => b * (k : R)) (fun k => c * (k : R)) j := by
              rw [hqf]
              simp only [Nat.cast_succ, mul_add, mul_one, map_add]
              ring
  refine ⟨h1, ?_⟩
  have hu :
      PowerSeries.coeff 0
        (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) = 1 := by
    simp
  apply eq_of_mul_left_coeff_zero_one hu
  rw [h1, mul_ringInverse_of_coeff_zero_one hu]

/-- Symmetric quadratic pairing identity: pairing complementary factors `(a, b)` and `(b, a)`
cancels the quadratic `a*b*x^2`, cubic `(a^2 + b^2)*x^3`, and quartic `a*b*x^4` terms, leaving
`1 + (a + b)*(x + x^2)`. -/
theorem quadratic_pairing_identity {R : Type*} [CommRing R] (a b : R) :
    (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
        (1 + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2) -
      Polynomial.X ^ 2 *
        (Polynomial.C a + Polynomial.C b * Polynomial.X) *
        (Polynomial.C b + Polynomial.C a * Polynomial.X) =
    1 + Polynomial.C (a + b) * (Polynomial.X + Polynomial.X ^ 2) := by
  rw [map_add]
  ring

/-- Hanna's Formula `(2)`: the `n`-th summand `termSeries n` factors as `x^n * treeRowPoly n` times
the reciprocal of `prod_{k=1..n} (1 + k*x + (n - k + 1)*x^2)`, where `treeRowPoly n` gives row
`n + 1` of the labeled-rooted-tree triangle OEIS A067948. -/
theorem termSeries_eq_treeRowPoly (n : ℕ) :
    termSeries n =
      PowerSeries.X ^ n * (treeRowPoly n : PowerSeries ℤ) *
        (Finset.Icc 1 n).prod fun k =>
          Ring.inverse
            (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
              PowerSeries.C ((n - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2) := by
  unfold termSeries factorSeries treeRowPoly
  rw [Finset.prod_mul_distrib, poly_coe_prod, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]

/-- Structural properties of the shifted OEIS A067948 numerator row polynomials `treeRowPoly n`:
Cayley row sum `(n + 1)^n`, boundary coefficients `n!`, palindromic symmetry
`coeff (n - k) = coeff k`, and strict coefficient positivity for `0 <= k <= n`. -/
theorem treeRowPoly_properties (n : ℕ) :
    (treeRowPoly n).eval 1 = (n + 1 : ℤ) ^ n ∧
      (treeRowPoly n).coeff 0 = (n.factorial : ℤ) ∧
      (treeRowPoly n).coeff n = (n.factorial : ℤ) ∧
      (∀ k : ℕ, k ≤ n → (treeRowPoly n).coeff (n - k) = (treeRowPoly n).coeff k) ∧
      (∀ k : ℕ, k ≤ n → 0 < (treeRowPoly n).coeff k) := by
  have hfac : ∀ m : ℕ, ((Finset.Icc 1 m).prod fun k => (k : ℤ)) = (m.factorial : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ]
      push_cast
      ring
  have heval1 : (treeRowPoly n).eval 1 = (n + 1 : ℤ) ^ n := by
    unfold treeRowPoly
    rw [Polynomial.eval_prod]
    have hrw :
        ((Finset.Icc 1 n).prod fun k =>
          (Polynomial.C (k : ℤ) + Polynomial.C ((n - k + 1 : ℕ) : ℤ) * Polynomial.X).eval 1) =
        (Finset.Icc 1 n).prod fun _ => (n + 1 : ℤ) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_one]
      omega
    rw [hrw, Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega]
  have hc0 : (treeRowPoly n).coeff 0 = (n.factorial : ℤ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold treeRowPoly
    rw [Polynomial.eval_prod]
    simpa using hfac n
  have hpos_gen : ∀ (S : Finset ℕ) (a b : ℕ → ℤ),
      (∀ i ∈ S, 0 < a i ∧ 0 < b i) →
      (∀ m : ℕ, S.card < m →
        ((S.prod fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff m = 0) ∧
      ((S.prod fun i =>
        Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff S.card = S.prod b ∧
      (∀ k : ℕ, k ≤ S.card →
        0 < ((S.prod fun i =>
          Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff k) := by
    intro S a b
    refine Finset.induction_on S ?_ ?_
    · intro _
      refine ⟨?_, by simp, ?_⟩
      · intro m hm
        rw [Finset.card_empty] at hm
        rw [Finset.prod_empty, Polynomial.coeff_one, if_neg (by omega)]
      · intro k hk
        rw [Finset.card_empty, Nat.le_zero] at hk
        subst hk
        simp
    · intro i T hiT ih hpos
      rcases ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj)) with ⟨ih_gt, ih_top, ih_pos⟩
      rcases hpos i (Finset.mem_insert_self i T) with ⟨hai, hbi⟩
      set G : Polynomial ℤ := T.prod fun j =>
        Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X
      rw [Finset.prod_insert hiT, Finset.card_insert_of_notMem hiT, Finset.prod_insert hiT]
      have hstep : ∀ m : ℕ,
          ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) * G).coeff m =
            a i * G.coeff m + b i * (if m = 0 then 0 else G.coeff (m - 1)) := by
        intro m
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
          Polynomial.coeff_C_mul, poly_coeff_X_mul]
      refine ⟨?_, ?_, ?_⟩
      · intro m hm
        rw [hstep m, ih_gt m (by omega), if_neg (by omega), ih_gt (m - 1) (by omega)]
        ring
      · rw [hstep (T.card + 1), ih_gt (T.card + 1) (by omega), if_neg (by omega),
          Nat.add_sub_cancel, ih_top]
        ring
      · intro k hk
        rw [hstep k]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, mul_zero, add_zero]
          exact mul_pos hai (ih_pos 0 (Nat.zero_le _))
        · rw [if_neg hk0]
          by_cases hkT : k ≤ T.card
          · exact add_pos (mul_pos hai (ih_pos k hkT)) (mul_pos hbi (ih_pos (k - 1) (by omega)))
          · have hkeq : k = T.card + 1 := by omega
            subst hkeq
            rw [ih_gt (T.card + 1) (by omega), mul_zero, zero_add, Nat.add_sub_cancel]
            exact mul_pos hbi (ih_pos T.card le_rfl)
  have hcard : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  rcases hpos_gen (Finset.Icc 1 n) (fun k => (k : ℤ)) (fun k => ((n - k + 1 : ℕ) : ℤ))
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact ⟨by exact_mod_cast hk.1, by exact_mod_cast (show 0 < n - k + 1 by omega)⟩) with
    ⟨_, htop, hpos⟩
  rw [hcard] at htop hpos
  have hcn : (treeRowPoly n).coeff n = (n.factorial : ℤ) := by
    change ((Finset.Icc 1 n).prod fun k =>
      Polynomial.C (k : ℤ) + Polynomial.C ((n - k + 1 : ℕ) : ℤ) * Polynomial.X).coeff n = _
    rw [htop, ← hfac n]
    refine Finset.prod_bij (fun k _ => n - k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨n - j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hpal : ∀ k : ℕ, k ≤ n → (treeRowPoly n).coeff (n - k) = (treeRowPoly n).coeff k := by
    have hrev : ∀ (S : Finset ℕ) (a b : ℕ → ℤ) (k : ℕ), k ≤ S.card →
        ((S.prod fun i =>
          Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)).coeff (S.card - k) =
        ((S.prod fun i =>
          Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff k := by
      intro S a b
      refine Finset.induction_on S ?_ ?_
      · intro k hk
        rw [Finset.card_empty, Nat.le_zero] at hk
        subst hk
        simp
      · intro i T hiT ih k hk
        rw [Finset.prod_insert hiT, Finset.prod_insert hiT, Finset.card_insert_of_notMem hiT]
        rw [Finset.card_insert_of_notMem hiT] at hk
        set G1 := T.prod fun j => Polynomial.C (b j) + Polynomial.C (a j) * Polynomial.X
        set G2 := T.prod fun j => Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X
        have hdeg1 : ∀ m : ℕ, T.card < m → G1.coeff m = 0 := by
          intro m hm
          refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hm)
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          calc
            (T.sum fun j =>
                (Polynomial.C (b j) + Polynomial.C (a j) * Polynomial.X).natDegree)
                ≤ T.sum fun _ => 1 := by
                    apply Finset.sum_le_sum
                    intro j _
                    rw [add_comm]
                    exact Polynomial.natDegree_linear_le
            _ = T.card := by simp
        have hdeg2 : ∀ m : ℕ, T.card < m → G2.coeff m = 0 := by
          intro m hm
          refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hm)
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          calc
            (T.sum fun j =>
                (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X).natDegree)
                ≤ T.sum fun _ => 1 := by
                    apply Finset.sum_le_sum
                    intro j _
                    rw [add_comm]
                    exact Polynomial.natDegree_linear_le
            _ = T.card := by simp
        rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, mul_assoc, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, poly_coeff_X_mul, poly_coeff_X_mul]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.sub_zero, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true,
            mul_zero, add_zero]
          rw [hdeg1 (T.card + 1) (by omega), mul_zero, zero_add]
          simpa using congrArg (a i * ·) (ih 0 (Nat.zero_le _))
        · by_cases hkT : k ≤ T.card
          · rw [if_neg (by omega), if_neg hk0,
              show T.card + 1 - k = T.card - (k - 1) by omega,
              show T.card - (k - 1) - 1 = T.card - k by omega, ih (k - 1) (by omega), ih k hkT]
            ring
          · have hkeq : k = T.card + 1 := by omega
            subst hkeq
            simp only [Nat.sub_self, ite_true, mul_zero, add_zero, Nat.add_one_ne_zero, ite_false,
              Nat.add_sub_cancel]
            rw [hdeg2 (T.card + 1) (by omega), mul_zero, zero_add]
            have hT := ih T.card le_rfl
            rw [Nat.sub_self] at hT
            rw [hT]
    intro k hk
    have hswap :
        treeRowPoly n =
          (Finset.Icc 1 n).prod fun j =>
            Polynomial.C ((n - j + 1 : ℕ) : ℤ) + Polynomial.C (j : ℤ) * Polynomial.X := by
      unfold treeRowPoly
      refine Finset.prod_bij (fun j _ => n - j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j1 hj1 j2 hj2 h
        rw [Finset.mem_Icc] at hj1 hj2
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨n - j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [show n - (n - j + 1) + 1 = j by omega]
    have hh := hrev (Finset.Icc 1 n) (fun j => (j : ℤ)) (fun j => ((n - j + 1 : ℕ) : ℤ))
      k (by rw [hcard]; exact hk)
    rw [hcard] at hh
    conv_lhs => rw [hswap]
    exact hh
  exact ⟨heval1, hc0, hcn, hpal, hpos⟩

/-! ## Section 5: Explicit cyclotomic rational generating functions, exact minimal periods,
Hanna's conjectures, `2`-adic valuations, nonvanishing, and initial terms -/

/-! ### Verified modular polynomial arithmetic via coefficient lists -/

private noncomputable def ofListMod (m : ℕ) : List ℕ → Polynomial (ZMod m)
  | [] => 0
  | c :: cs => Polynomial.C (c : ZMod m) + Polynomial.X * ofListMod m cs

private lemma coeff_ofListMod (m : ℕ) :
    ∀ (as : List ℕ) (k : ℕ), (ofListMod m as).coeff k = ((as.getD k 0 : ℕ) : ZMod m)
  | [], _ => by simp [ofListMod]
  | _ :: _, 0 => by simp [ofListMod]
  | _ :: cs, k + 1 => by simp [ofListMod, Polynomial.coeff_X_mul, coeff_ofListMod m cs k]

private lemma coeff_ofListMod_of_length (m : ℕ) :
    ∀ (as : List ℕ) {k : ℕ}, as.length ≤ k → (ofListMod m as).coeff k = 0
  | [], _, _ => by simp [ofListMod]
  | _ :: _, 0, hk => absurd hk (by simp)
  | _ :: cs, k + 1, hk => by
    simp only [ofListMod, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul]
    exact coeff_ofListMod_of_length m cs (by simp at hk; omega)

private def ltrim : List ℕ → List ℕ
  | [] => []
  | c :: cs =>
    match ltrim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

private lemma ofListMod_ltrim (m : ℕ) :
    ∀ as : List ℕ, ofListMod m (ltrim as) = ofListMod m as
  | [] => rfl
  | c :: cs => by
    have ih := ofListMod_ltrim m cs
    simp only [ltrim]
    cases h : ltrim cs with
    | nil =>
      rw [h] at ih
      by_cases hc : c = 0
      · subst hc
        simp [ofListMod, ← ih]
      · simp [beq_false_of_ne hc, ofListMod, ← ih]
    | cons t ts =>
      rw [h] at ih
      change Polynomial.C (c : ZMod m) + Polynomial.X * ofListMod m (t :: ts) =
        Polynomial.C (c : ZMod m) + Polynomial.X * ofListMod m cs
      rw [ih]

private def lnorm (m : ℕ) (as : List ℕ) : List ℕ :=
  ltrim (as.map fun c => c % m)

private lemma natCast_mod_zmod (m c : ℕ) : ((c % m : ℕ) : ZMod m) = (c : ZMod m) := by
  conv_rhs => rw [← Nat.mod_add_div c m]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private lemma ofListMod_map_mod (m : ℕ) :
    ∀ as : List ℕ, ofListMod m (as.map fun c => c % m) = ofListMod m as
  | [] => rfl
  | c :: cs => by simp only [List.map_cons, ofListMod, natCast_mod_zmod, ofListMod_map_mod m cs]

private lemma ofListMod_lnorm (m : ℕ) (as : List ℕ) :
    ofListMod m (lnorm m as) = ofListMod m as :=
  (ofListMod_ltrim m _).trans (ofListMod_map_mod m as)

private lemma ofListMod_eq_of_lnorm {m : ℕ} {as bs : List ℕ} (h : lnorm m as = lnorm m bs) :
    ofListMod m as = ofListMod m bs := by
  rw [← ofListMod_lnorm m as, h, ofListMod_lnorm m bs]

private def leqAt (m : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _, [], [] => true
  | k + 1, [], b :: bs => (b % m == 0) && leqAt m k [] bs
  | k + 1, a :: as, [] => (a % m == 0) && leqAt m k as []
  | k + 1, a :: as, b :: bs => (a % m == b % m) && leqAt m k as bs

private def ldrop : ℕ → List ℕ → List ℕ
  | 0, as => as
  | _, [] => []
  | k + 1, _ :: as => ldrop k as

private lemma leqAt_spec (m : ℕ) :
    ∀ (k : ℕ) (as bs : List ℕ), leqAt m k as bs = true →
      ∀ i < k, as.getD i 0 % m = bs.getD i 0 % m
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ + 1, [], [], _, _, _ => rfl
  | _ + 1, [], b :: _, h, 0, _ => by
      simp only [leqAt, Bool.and_eq_true, beq_iff_eq] at h
      exact (Nat.zero_mod m).trans h.1.symm
  | k + 1, [], _ :: bs, h, i + 1, hi => by
      simp only [leqAt, Bool.and_eq_true] at h
      exact leqAt_spec m k [] bs h.2 i (Nat.lt_of_succ_lt_succ hi)
  | _ + 1, a :: _, [], h, 0, _ => by
      simp only [leqAt, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.trans (Nat.zero_mod m).symm
  | k + 1, _ :: as, [], h, i + 1, hi => by
      simp only [leqAt, Bool.and_eq_true] at h
      exact leqAt_spec m k as [] h.2 i (Nat.lt_of_succ_lt_succ hi)
  | _ + 1, _ :: _, _ :: _, h, 0, _ => by
      simp only [leqAt, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
  | k + 1, _ :: as, _ :: bs, h, i + 1, hi => by
      simp only [leqAt, Bool.and_eq_true] at h
      exact leqAt_spec m k as bs h.2 i (Nat.lt_of_succ_lt_succ hi)

private lemma ldrop_getD :
    ∀ (d i : ℕ) (as : List ℕ), (ldrop d as).getD i 0 = as.getD (d + i) 0
  | 0, _, _ => by rw [ldrop, zero_add]
  | _ + 1, _, [] => rfl
  | d + 1, i, _ :: as => by
      rw [ldrop, ldrop_getD d i as, show d + 1 + i = d + i + 1 by omega]
      rfl

private lemma ofListMod_eq_of_step {m : ℕ} :
    ∀ {as bs : List ℕ},
      leqAt m 35 as bs = true →
      ofListMod m (ldrop 35 as) = ofListMod m (ldrop 35 bs) →
      ofListMod m as = ofListMod m bs := by
  intro as bs h0 hrest
  ext k
  by_cases hk : k < 35
  · rw [coeff_ofListMod, coeff_ofListMod, ← natCast_mod_zmod m (as.getD k 0),
      ← natCast_mod_zmod m (bs.getD k 0)]
    exact congrArg (Nat.cast : ℕ → ZMod m) (leqAt_spec m 35 as bs h0 k hk)
  · have hc := congrArg (fun p : Polynomial (ZMod m) => p.coeff (k - 35)) hrest
    rw [coeff_ofListMod, coeff_ofListMod, ldrop_getD, ldrop_getD,
      show 35 + (k - 35) = k by omega, ← coeff_ofListMod, ← coeff_ofListMod] at hc
    exact hc

private lemma ofListMod_eq_of_leq2 {m : ℕ} {as bs : List ℕ}
    (h0 : leqAt m 35 as bs = true)
    (h1 : leqAt m 35 (ldrop 35 as) (ldrop 35 bs) = true)
    (ha : ldrop 35 (ldrop 35 as) = [])
    (hb : ldrop 35 (ldrop 35 bs) = []) :
    ofListMod m as = ofListMod m bs :=
  ofListMod_eq_of_step h0 (ofListMod_eq_of_step h1 (by rw [ha, hb]))

private lemma ofListMod_eq_of_leq4 {m : ℕ} {as bs : List ℕ}
    (h0 : leqAt m 35 as bs = true)
    (h1 : leqAt m 35 (ldrop 35 as) (ldrop 35 bs) = true)
    (h2 : leqAt m 35 (ldrop 35 (ldrop 35 as)) (ldrop 35 (ldrop 35 bs)) = true)
    (h3 : leqAt m 35 (ldrop 35 (ldrop 35 (ldrop 35 as)))
      (ldrop 35 (ldrop 35 (ldrop 35 bs))) = true)
    (ha : ldrop 35 (ldrop 35 (ldrop 35 (ldrop 35 as))) = [])
    (hb : ldrop 35 (ldrop 35 (ldrop 35 (ldrop 35 bs))) = []) :
    ofListMod m as = ofListMod m bs :=
  ofListMod_eq_of_step h0
    (ofListMod_eq_of_step h1 (ofListMod_eq_of_step h2 (ofListMod_eq_of_step h3 (by rw [ha, hb]))))

private def laddMod (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map fun b => b % m
  | as, [] => as.map fun a => a % m
  | a :: as, b :: bs => ((a + b) % m) :: laddMod m as bs

private lemma ofListMod_laddMod (m : ℕ) :
    ∀ as bs : List ℕ, ofListMod m (laddMod m as bs) = ofListMod m as + ofListMod m bs
  | [], bs => by simp [laddMod, ofListMod, ofListMod_map_mod]
  | _ :: _, [] => by simp [laddMod, ofListMod, ofListMod_map_mod]
  | _ :: as, _ :: bs => by
    simp only [laddMod, ofListMod, natCast_mod_zmod, Nat.cast_add, map_add,
      ofListMod_laddMod m as bs]
    ring

private def lnegMod (m : ℕ) (as : List ℕ) : List ℕ :=
  as.map fun a => (m - a % m) % m

private lemma ofListMod_lnegMod (m : ℕ) (hm : 0 < m) :
    ∀ as : List ℕ, ofListMod m (lnegMod m as) = -ofListMod m as
  | [] => by simp [lnegMod, ofListMod]
  | a :: as => by
    have hlt : a % m ≤ m := le_of_lt (Nat.mod_lt a hm)
    have hc : (((m - a % m) % m : ℕ) : ZMod m) = -(a : ZMod m) := by
      rw [natCast_mod_zmod, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, natCast_mod_zmod]
    have ih := ofListMod_lnegMod m hm as
    simp only [lnegMod, List.map_cons, ofListMod, hc, map_neg] at ih ⊢
    rw [ih]
    ring

private def lsubMod (m : ℕ) (as bs : List ℕ) : List ℕ :=
  laddMod m as (lnegMod m bs)

private lemma ofListMod_lsubMod (m : ℕ) (hm : 0 < m) (as bs : List ℕ) :
    ofListMod m (lsubMod m as bs) = ofListMod m as - ofListMod m bs := by
  rw [lsubMod, ofListMod_laddMod, ofListMod_lnegMod m hm, sub_eq_add_neg]

private def lscaleMod (m c : ℕ) (as : List ℕ) : List ℕ :=
  as.map fun a => c * a % m

private lemma ofListMod_lscaleMod (m c : ℕ) :
    ∀ as : List ℕ, ofListMod m (lscaleMod m c as) = Polynomial.C (c : ZMod m) * ofListMod m as
  | [] => by simp [lscaleMod, ofListMod]
  | a :: as => by
    have ih := ofListMod_lscaleMod m c as
    simp only [lscaleMod, List.map_cons, ofListMod, natCast_mod_zmod, Nat.cast_mul,
      map_mul] at ih ⊢
    rw [ih]
    ring

private def lmulMod (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => laddMod m (lscaleMod m a bs) (0 :: lmulMod m as bs)

private lemma ofListMod_lmulMod (m : ℕ) :
    ∀ as bs : List ℕ, ofListMod m (lmulMod m as bs) = ofListMod m as * ofListMod m bs
  | [], _ => by simp [lmulMod, ofListMod]
  | _ :: as, bs => by
    simp only [lmulMod, ofListMod_laddMod, ofListMod_lscaleMod, ofListMod,
      Nat.cast_zero, map_zero, zero_add, ofListMod_lmulMod m as bs]
    ring

private def lpowMod (m : ℕ) (as : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => lmulMod m (lpowMod m as e) as

private lemma ofListMod_lpowMod (m : ℕ) (as : List ℕ) :
    ∀ e : ℕ, ofListMod m (lpowMod m as e) = ofListMod m as ^ e
  | 0 => by simp [lpowMod, ofListMod]
  | e + 1 => by rw [lpowMod, ofListMod_lmulMod, ofListMod_lpowMod m as e, pow_succ]

private def lshift : ℕ → List ℕ → List ℕ
  | 0, as => as
  | k + 1, as => 0 :: lshift k as

private lemma ofListMod_lshift (m : ℕ) :
    ∀ (k : ℕ) (as : List ℕ), ofListMod m (lshift k as) = Polynomial.X ^ k * ofListMod m as
  | 0, _ => by simp [lshift]
  | k + 1, as => by
    simp only [lshift, ofListMod, Nat.cast_zero, map_zero, zero_add, ofListMod_lshift m k as,
      pow_succ']
    ring

private def loneSub (m T : ℕ) : List ℕ :=
  lsubMod m [1] (lshift T [1])

private lemma ofListMod_loneSub (m T : ℕ) (hm : 0 < m) :
    ofListMod m (loneSub m T) = 1 - Polynomial.X ^ T := by
  simp [loneSub, ofListMod_lsubMod m hm, ofListMod_lshift, ofListMod]

private def lprodIcc (m : ℕ) (f : ℕ → List ℕ) (start : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => lmulMod m (lprodIcc m f start n) (f (start + n))

private lemma ofListMod_lprodIcc (m : ℕ) (f : ℕ → List ℕ) (start : ℕ) (h1 : 1 ≤ start) :
    ∀ n : ℕ, ofListMod m (lprodIcc m f start n) =
      (Finset.Icc start (start + n - 1)).prod fun k => ofListMod m (f k)
  | 0 => by
    rw [Finset.Icc_eq_empty (by omega)]
    simp [lprodIcc, ofListMod]
  | n + 1 => by
    rw [lprodIcc, ofListMod_lmulMod, ofListMod_lprodIcc m f start h1 n]
    cases n with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, one_mul,
        show start + 1 - 1 = start by omega, Finset.Icc_self, Finset.prod_singleton, add_zero]
    | succ t =>
      have htop := Finset.prod_Icc_succ_top (a := start) (b := start + (t + 1) - 1) (by omega)
        (fun k => ofListMod m (f k))
      rw [show start + (t + 1) - 1 + 1 = start + (t + 1) by omega] at htop
      rw [show start + (t + 1 + 1) - 1 = start + (t + 1) by omega]
      exact htop.symm

private def lsumRange (m : ℕ) (f : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => laddMod m (lsumRange m f n) (f n)

private lemma ofListMod_lsumRange (m : ℕ) (f : ℕ → List ℕ) :
    ∀ n : ℕ, ofListMod m (lsumRange m f n) =
      (Finset.range n).sum fun i => ofListMod m (f i)
  | 0 => by simp [lsumRange, ofListMod]
  | n + 1 => by
    rw [lsumRange, ofListMod_laddMod, ofListMod_lsumRange m f n,
      Finset.sum_range_succ]

private def llinFac (m a k : ℕ) : List ℕ :=
  [k % m, (a + 1 + m - k % m) % m]

private def lquadFac (m a k : ℕ) : List ℕ :=
  [1, k % m, (a + 1 + m - k % m) % m]

private lemma ofListMod_llinFac (m a k : ℕ) (hm : 0 < m) :
    ofListMod m (llinFac m a k) =
      Polynomial.C (k : ZMod m) +
        Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X := by
  have hle : k % m ≤ a + 1 + m := by
    have := Nat.mod_lt k hm
    omega
  have hsub : (((a + 1 + m - k % m) % m : ℕ) : ZMod m) = (a + 1 : ZMod m) - (k : ZMod m) := by
    rw [natCast_mod_zmod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, add_zero, natCast_mod_zmod]
  simp only [llinFac, ofListMod, natCast_mod_zmod, hsub, mul_zero, add_zero]
  ring

private lemma ofListMod_lquadFac (m a k : ℕ) (hm : 0 < m) :
    ofListMod m (lquadFac m a k) =
      1 + Polynomial.C (k : ZMod m) * Polynomial.X +
        Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X ^ 2 := by
  have hle : k % m ≤ a + 1 + m := by
    have := Nat.mod_lt k hm
    omega
  have hsub : (((a + 1 + m - k % m) % m : ℕ) : ZMod m) = (a + 1 : ZMod m) - (k : ZMod m) := by
    rw [natCast_mod_zmod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, add_zero, natCast_mod_zmod]
  simp only [lquadFac, ofListMod, Nat.cast_one, map_one, natCast_mod_zmod, hsub, mul_zero,
    add_zero]
  ring

private def lblockDen (m a : ℕ) : List ℕ :=
  lsubMod m (lprodIcc m (lquadFac m a) 1 m) (lshift m (lprodIcc m (llinFac m a) 1 m))

private lemma ofListMod_lblockDen (m a : ℕ) (hm : 1 ≤ m) :
    ofListMod m (lblockDen m a) = blockDenPoly m a := by
  rw [lblockDen, ofListMod_lsubMod m hm, ofListMod_lshift, ofListMod_lprodIcc m _ 1 le_rfl,
    ofListMod_lprodIcc m _ 1 le_rfl, show 1 + m - 1 = m by omega]
  simp only [ofListMod_lquadFac m a _ hm, ofListMod_llinFac m a _ hm]
  rfl

private def lblockNum (m a : ℕ) : List ℕ :=
  lshift a
    (lmulMod m (lprodIcc m (llinFac m a) 1 a) (lprodIcc m (lquadFac m a) (a + 1) (m - a)))

private lemma ofListMod_lblockNum (m a : ℕ) (hm : 1 ≤ m) (ha : a ≤ m) :
    ofListMod m (lblockNum m a) = blockNumPoly m a := by
  rw [lblockNum, ofListMod_lshift, ofListMod_lmulMod, ofListMod_lprodIcc m _ 1 le_rfl,
    ofListMod_lprodIcc m _ (a + 1) (by omega)]
  unfold blockNumPoly
  rw [mul_assoc]
  congr 2
  · cases a with
    | zero => simp
    | succ t =>
      rw [show 1 + (t + 1) - 1 = t + 1 by omega]
      exact Finset.prod_congr rfl (fun k _ => ofListMod_llinFac m (t + 1) k hm)
  · by_cases ham : a = m
    · subst ham
      rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.prod_empty,
        Finset.prod_empty]
    · rw [show a + 1 + (m - a) - 1 = m by omega]
      exact Finset.prod_congr rfl (fun k _ => ofListMod_lquadFac m a k hm)

private lemma ofListMod_cyclotomicThree (m : ℕ) :
    ofListMod m [1, 1, 1] = cyclotomicThree (ZMod m) := by
  simp only [ofListMod, cyclotomicThree, Nat.cast_one, map_one, mul_zero, add_zero]
  ring

private lemma map_ofListMod {m d : ℕ} (hd : d ∣ m) :
    ∀ as : List ℕ,
      Polynomial.map (ZMod.castHom hd (ZMod d)) (ofListMod m as) = ofListMod d as
  | [] => by simp [ofListMod]
  | _ :: cs => by simp [ofListMod, map_ofListMod hd cs]

private lemma zmod_castHom_ogfMod {m d : ℕ} (hd : d ∣ m) :
    PowerSeries.map (ZMod.castHom hd (ZMod d)) (ogfMod m) = ogfMod d := by
  ext n
  rw [PowerSeries.coeff_map, coeff_ogfMod, coeff_ogfMod, map_intCast]

private lemma zmod_castHom_cyclotomicThree {m d : ℕ} (hd : d ∣ m) :
    Polynomial.map (ZMod.castHom hd (ZMod d)) (cyclotomicThree (ZMod m)) =
      cyclotomicThree (ZMod d) := by
  simp [cyclotomicThree]

private lemma map_poly_coe_powerSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Polynomial R) :
    PowerSeries.map φ (P : PowerSeries R) = (Polynomial.map φ P : PowerSeries S) := by
  ext n
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

private lemma coeff_zero_cyclotomicThree_pow (R : Type*) [CommRing R] (e : ℕ) :
    (cyclotomicThree R ^ e).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
  simp [cyclotomicThree]

private lemma zmod_val_ne {m : ℕ} [NeZero m] {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

private def lcountZeros (m : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, as => (if as.getD 0 0 % m == 0 then 1 else 0) + lcountZeros m n as.tail

private lemma ldrop_nil : ∀ d : ℕ, ldrop d ([] : List ℕ) = []
  | 0 => rfl
  | _ + 1 => rfl

private lemma lcountZeros_add (m : ℕ) :
    ∀ (a b : ℕ) (as : List ℕ),
      lcountZeros m (a + b) as = lcountZeros m a as + lcountZeros m b (ldrop a as)
  | 0, _, _ => by simp [lcountZeros, ldrop]
  | a + 1, b, [] => by
      have hab : a + 1 + b = (a + b) + 1 := by omega
      rw [hab, lcountZeros, lcountZeros, List.tail_nil, lcountZeros_add m a b [], ldrop_nil a,
        show ldrop (a + 1) ([] : List ℕ) = [] from rfl, add_assoc]
  | a + 1, b, _ :: as => by
      rw [show a + 1 + b = (a + b) + 1 by omega, lcountZeros, lcountZeros, ldrop, List.tail_cons,
        lcountZeros_add m a b as, add_assoc]

private lemma lcountZeros_eq_card {m : ℕ} [NeZero m] :
    ∀ (k : ℕ) (as : List ℕ), (∀ n < k, (seqA n : ZMod m) = ((as.getD n 0 : ℕ) : ZMod m)) →
      ((Finset.range k).filter fun n => seqA n ≡ 0 [ZMOD (m : ℤ)]).card = lcountZeros m k as
  | 0, _, _ => by simp [lcountZeros]
  | k + 1, as, h => by
    rw [show lcountZeros m (k + 1) as =
      lcountZeros m k as + (if (ldrop k as).getD 0 0 % m == 0 then 1 else 0) by
        simpa [lcountZeros] using lcountZeros_add m k 1 as]
    rw [ldrop_getD, add_zero, Finset.range_add_one, Finset.filter_insert]
    have ih := lcountZeros_eq_card k as (fun n hn => h n (by omega))
    have hiff : seqA k ≡ 0 [ZMOD (m : ℤ)] ↔ as.getD k 0 % m = 0 := by
      rw [int_modEq_iff_zmod_eq, Int.cast_zero, h k (by omega), ← natCast_mod_zmod]
      constructor
      · intro hz
        by_contra hne
        exact zmod_val_ne (Nat.mod_lt _ (NeZero.pos m)) (NeZero.pos m) hne (by simpa using hz)
      · intro hz
        rw [hz, Nat.cast_zero]
    by_cases hmod : seqA k ≡ 0 [ZMOD (m : ℤ)]
    · rw [if_pos hmod, Finset.card_insert_of_notMem (by simp), ih,
        beq_iff_eq.mpr (hiff.mp hmod), if_pos rfl]
    · rw [if_neg hmod, ih, beq_false_of_ne (fun he => hmod (hiff.mpr he)),
        if_neg Bool.false_ne_true, add_zero]

private def lallPosModExcept (m skip : ℕ) (as : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => lallPosModExcept m skip as k && ((k == skip) || !(as.getD k 0 % m == 0))

private lemma lallPosModExcept_spec {m skip : ℕ} [NeZero m] (as : List ℕ) :
    ∀ k : ℕ, lallPosModExcept m skip as k = true →
      ∀ r < k, r ≠ skip → ((as.getD r 0 : ℕ) : ZMod m) ≠ 0
  | 0, _, r, hr, _ => absurd hr (Nat.not_lt_zero r)
  | k + 1, hok, r, hr, hne => by
    simp only [lallPosModExcept, Bool.and_eq_true] at hok
    by_cases hrk : r = k
    · subst hrk
      have hsk : (r == skip) = false := beq_false_of_ne hne
      have hnz : as.getD r 0 % m ≠ 0 := by
        rcases hok with ⟨_, h2⟩
        rw [hsk, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
        exact h2
      rw [← natCast_mod_zmod]
      simpa using zmod_val_ne (Nat.mod_lt _ (NeZero.pos m)) (NeZero.pos m) hnz
    · exact lallPosModExcept_spec as k hok.1 r (by omega) hne

/-! ### Minimal period and periodic-table evaluation -/

private lemma isPeriodicModFrom_mul {m T n0 : ℕ} (h : IsPeriodicModFrom m T n0) :
    ∀ c : ℕ, IsPeriodicModFrom m (T * c) n0
  | 0 => fun _ _ => by simp [Int.ModEq.refl]
  | c + 1 => fun n hn => by
      rw [Nat.mul_succ, ← add_assoc]
      exact (h (n + T * c) (by omega)).trans (isPeriodicModFrom_mul h c n hn)

private lemma isPeriodicModFrom_gcd {m T T' n0 N : ℕ} (hT : 0 < T) (hT' : 0 < T')
    (h1 : IsPeriodicModFrom m T n0) (h2 : IsPeriodicModFrom m T' N) :
    IsPeriodicModFrom m (Nat.gcd T T') (max n0 N) := by
  set d := Nat.gcd T T'
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left T' hT
  have hbez : (d : ℤ) = (T : ℤ) * Nat.gcdA T T' + (T' : ℤ) * Nat.gcdB T T' :=
    Nat.gcd_eq_gcd_ab T T'
  set a : ℤ := Nat.gcdA T T'
  set b : ℤ := Nat.gcdB T T'
  intro n hn
  have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hN : N ≤ n := le_trans (le_max_right _ _) hn
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · set u := a.toNat
      set v := b.toNat
      have huv : d = T * u + T' * v := by
        have h1 : (d : ℤ) = (T : ℤ) * (u : ℤ) + (T' : ℤ) * (v : ℤ) := by
          rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
          exact hbez
        exact_mod_cast h1
      rw [huv, ← add_assoc]
      exact (isPeriodicModFrom_mul h2 v (n + T * u) (by omega)).trans
        (isPeriodicModFrom_mul h1 u n hn0)
    · set u := a.toNat
      set v := (-b).toNat
      have huv : T * u = d + T' * v := by
        have h1 : (T : ℤ) * (u : ℤ) = (d : ℤ) + (T' : ℤ) * (v : ℤ) := by
          rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (show 0 ≤ -b by omega)]
          linear_combination -hbez
        exact_mod_cast h1
      have hL : seqA (n + T * u) ≡ seqA n [ZMOD (m : ℤ)] := isPeriodicModFrom_mul h1 u n hn0
      rw [huv, ← add_assoc] at hL
      exact (isPeriodicModFrom_mul h2 v (n + d) (by omega)).symm.trans hL
  · have hb : 0 ≤ b := by
      by_contra hbneg
      have hTa : (T : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have hTb : (T' : ℤ) * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    set u := (-a).toNat
    set v := b.toNat
    have huv : T' * v = d + T * u := by
      have h1 : (T' : ℤ) * (v : ℤ) = (d : ℤ) + (T : ℤ) * (u : ℤ) := by
        rw [Int.toNat_of_nonneg (show 0 ≤ -a by omega), Int.toNat_of_nonneg hb]
        linear_combination -hbez
      exact_mod_cast h1
    have hL : seqA (n + T' * v) ≡ seqA n [ZMOD (m : ℤ)] := isPeriodicModFrom_mul h2 v n hN
    rw [huv, ← add_assoc] at hL
    exact (isPeriodicModFrom_mul h1 u (n + d) (by omega)).symm.trans hL

private lemma not_isPeriodicModFrom_of_witness {m T D n0 r : ℕ} (hT : 0 < T)
    (hper : IsPeriodicModFrom m T n0) (hr : n0 ≤ r)
    (hne : (seqA (r + D) : ZMod m) ≠ (seqA r : ZMod m)) :
    ∀ M : ℕ, ¬ IsPeriodicModFrom m D M := by
  intro M hD
  have hbig : M ≤ r + T * M := by
    have : 1 * M ≤ T * M := Nat.mul_le_mul_right M hT
    omega
  have h1 : seqA (r + T * M) ≡ seqA r [ZMOD (m : ℤ)] := isPeriodicModFrom_mul hper M r hr
  have h2 : seqA (r + D + T * M) ≡ seqA (r + D) [ZMOD (m : ℤ)] :=
    isPeriodicModFrom_mul hper M (r + D) (by omega)
  have h3 : seqA (r + T * M + D) ≡ seqA (r + T * M) [ZMOD (m : ℤ)] := hD (r + T * M) hbig
  rw [show r + T * M + D = r + D + T * M by omega] at h3
  exact hne ((int_modEq_iff_zmod_eq m _ _).mp (h2.symm.trans (h3.trans h1)))

private lemma isMinimalPeriodMod_of_divisors {m T n0 : ℕ} (hT : 0 < T)
    (hper : IsPeriodicModFrom m T n0)
    (hdiv : ∀ d : ℕ, 0 < d → d < T → d ∣ T → ∀ M : ℕ, ¬ IsPeriodicModFrom m d M)
    (hpre : n0 = 0 ∨ (seqA (n0 - 1 + T) : ZMod m) ≠ (seqA (n0 - 1) : ZMod m)) :
    IsMinimalPeriodMod m T n0 := by
  refine ⟨hT, hper, ?_, ?_⟩
  · intro T' hT' hlt N hper'
    set d := Nat.gcd T T'
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left T' hT
    have hd_le : d ≤ T' := Nat.le_of_dvd hT' (Nat.gcd_dvd_right T T')
    exact hdiv d hd_pos (by omega) (Nat.gcd_dvd_left T T') (max n0 N)
      (isPeriodicModFrom_gcd hT hT' hper hper')
  · intro n0' hlt hper'
    rcases hpre with rfl | hne
    · omega
    · exact hne ((int_modEq_iff_zmod_eq m _ _).mp (hper' (n0 - 1) (by omega)))

private lemma ogfMod_list_table_poly {m T n0 : ℕ} (hT : 0 < T)
    {dL uL iniL perL : List ℕ}
    (hD0 : (ofListMod m dL).coeff 0 = 1)
    (hrat : (ofListMod m dL : PowerSeries (ZMod m)) * ogfMod m =
      (ofListMod m uL : PowerSeries (ZMod m)))
    (hpoly : (1 - Polynomial.X ^ T) * ofListMod m uL =
      ofListMod m dL *
        ((1 - Polynomial.X ^ T) * ofListMod m iniL + Polynomial.X ^ n0 * ofListMod m perL))
    (hini_len : iniL.length ≤ n0) (hper_len : perL.length ≤ T) :
    (∀ n : ℕ, n < n0 → (seqA n : ZMod m) = ((iniL.getD n 0 : ℕ) : ZMod m)) ∧
      (∀ q r : ℕ, r < T → (seqA (n0 + T * q + r) : ZMod m) = ((perL.getD r 0 : ℕ) : ZMod m)) ∧
      IsPeriodicModFrom m T n0 := by
  set D := ofListMod m dL
  set U := ofListMod m uL
  set Pinit := ofListMod m iniL
  set Pper := ofListMod m perL
  have hDunit : PowerSeries.coeff 0 (D : PowerSeries (ZMod m)) = 1 := by
    rw [poly_coe_coeff_zero, hD0]
  set W : Polynomial (ZMod m) := (1 - Polynomial.X ^ T) * Pinit + Polynomial.X ^ n0 * Pper
  set OneSub : Polynomial (ZMod m) := 1 - Polynomial.X ^ T
  have h1sub : (OneSub : PowerSeries (ZMod m)) * ogfMod m = (W : PowerSeries (ZMod m)) := by
    apply eq_of_mul_left_coeff_zero_one hDunit
    have hL : (D : PowerSeries (ZMod m)) * ((OneSub : PowerSeries (ZMod m)) * ogfMod m) =
        ((OneSub * U : Polynomial (ZMod m)) : PowerSeries (ZMod m)) := by
      rw [Polynomial.coe_mul]
      calc
        (D : PowerSeries (ZMod m)) * ((OneSub : PowerSeries (ZMod m)) * ogfMod m)
            = (OneSub : PowerSeries (ZMod m)) * ((D : PowerSeries (ZMod m)) * ogfMod m) := by ring
        _ = (OneSub : PowerSeries (ZMod m)) * (U : PowerSeries (ZMod m)) := by rw [hrat]
    rw [hL, hpoly, Polynomial.coe_mul]
  have hdiff : ∀ k : ℕ,
      (seqA k : ZMod m) - Pinit.coeff k =
        (if T ≤ k then (seqA (k - T) : ZMod m) - Pinit.coeff (k - T) else 0) +
          (if n0 ≤ k then Pper.coeff (k - n0) else 0) := by
    intro k
    have hc := congrArg (PowerSeries.coeff k) h1sub
    dsimp only [OneSub] at hc
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, sub_mul,
      one_mul, map_sub, coeff_ogfMod, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe] at hc
    have hL : (if T ≤ k then PowerSeries.coeff (k - T) (ogfMod m) else 0) =
        (if T ≤ k then (seqA (k - T) : ZMod m) else 0) := by
      split_ifs <;> simp [coeff_ogfMod]
    rw [hL] at hc
    simp only [W, Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul'] at hc
    split_ifs at hc ⊢ <;> linear_combination hc
  have hinit : ∀ k : ℕ, n0 ≤ k → Pinit.coeff k = 0 :=
    fun k hk => coeff_ofListMod_of_length m iniL (le_trans hini_len hk)
  have hper_deg : ∀ k : ℕ, T ≤ k → Pper.coeff k = 0 :=
    fun k hk => coeff_ofListMod_of_length m perL (le_trans hper_len hk)
  have hlt_zero : ∀ n : ℕ, n < n0 → (seqA n : ZMod m) - Pinit.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rw [hdiff n, if_neg (show ¬ n0 ≤ n by omega), add_zero]
      split_ifs with hTn
      · exact ih (n - T) (by omega) (by omega)
      · rfl
  have hlt : ∀ n : ℕ, n < n0 → (seqA n : ZMod m) = ((iniL.getD n 0 : ℕ) : ZMod m) := by
    intro n hn
    rw [← coeff_ofListMod m iniL n]
    exact sub_eq_zero.mp (hlt_zero n hn)
  have hqr : ∀ q r : ℕ, r < T →
      (seqA (n0 + T * q + r) : ZMod m) = ((perL.getD r 0 : ℕ) : ZMod m) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      have hd := hdiff (n0 + r)
      rw [hinit (n0 + r) (by omega), sub_zero] at hd
      simp only [Nat.mul_zero, add_zero, ← coeff_ofListMod m perL r]
      rw [hd]
      by_cases hTnr : T ≤ n0 + r
      · rw [if_pos hTnr, hlt_zero (n0 + r - T) (by omega),
          if_pos (show n0 ≤ n0 + r by omega), show n0 + r - n0 = r by omega, zero_add]
      · rw [if_neg hTnr, if_pos (show n0 ≤ n0 + r by omega),
          show n0 + r - n0 = r by omega, zero_add]
    | succ q ih =>
      intro r hr
      set k := n0 + T * (q + 1) + r
      have hmul_s : T * (q + 1) = T * q + T := Nat.mul_succ T q
      have hksub : k - T = n0 + T * q + r := by omega
      have hd := hdiff k
      rw [hinit k (by omega), sub_zero, if_pos (show T ≤ k by omega), hksub,
        hinit (n0 + T * q + r) (by omega), sub_zero, if_pos (show n0 ≤ k by omega),
        hper_deg (k - n0) (by omega), add_zero] at hd
      rw [hd, ih r hr]
  refine ⟨hlt, hqr, ?_⟩
  intro n hn
  rw [int_modEq_iff_zmod_eq]
  set q := (n - n0) / T
  set r := (n - n0) % T
  have hr : r < T := Nat.mod_lt _ hT
  have hdivadd : T * q + r = n - n0 := Nat.div_add_mod (n - n0) T
  have hn_eq : n = n0 + T * q + r := by omega
  have hnT_eq : n + T = n0 + T * (q + 1) + r := by
    rw [Nat.mul_succ]
    omega
  conv_lhs => rw [hnT_eq]
  conv_rhs => rw [hn_eq]
  rw [hqr (q + 1) r hr, hqr q r hr]

private lemma ogfMod_list_table {m T n0 : ℕ} (hm : 0 < m) (hT : 0 < T)
    {dL uL iniL perL : List ℕ}
    (hD0 : (ofListMod m dL).coeff 0 = 1)
    (hrat : (ofListMod m dL : PowerSeries (ZMod m)) * ogfMod m =
      (ofListMod m uL : PowerSeries (ZMod m)))
    (hid : lnorm m (lmulMod m (loneSub m T) uL) =
      lnorm m (lmulMod m dL (laddMod m (lmulMod m (loneSub m T) iniL) (lshift n0 perL))))
    (hini_len : iniL.length ≤ n0) (hper_len : perL.length ≤ T) :
    (∀ n : ℕ, n < n0 → (seqA n : ZMod m) = ((iniL.getD n 0 : ℕ) : ZMod m)) ∧
      (∀ q r : ℕ, r < T → (seqA (n0 + T * q + r) : ZMod m) = ((perL.getD r 0 : ℕ) : ZMod m)) ∧
      IsPeriodicModFrom m T n0 :=
  ogfMod_list_table_poly hT hD0 hrat
    (by
      have h := ofListMod_eq_of_lnorm hid
      simpa only [ofListMod_lmulMod, ofListMod_laddMod, ofListMod_lshift,
        ofListMod_loneSub m T hm] using h)
    hini_len hper_len

/-! ### Cyclotomic rational generating functions modulo `32, 16, 8, 4, 2` -/

private def q32List : List ℕ :=
  [1, 6, 22, 27, 7, 6, 12, 31, 5, 4, 20, 13, 30, 30, 0, 28, 8, 8, 0, 16]

private def q16List : List ℕ :=
  [1, 4, 11, 7, 15, 9, 4, 7, 10, 10, 0, 4, 8, 8]

private def q8List : List ℕ :=
  [1, 4, 3, 7, 7, 1, 4, 7, 2, 2, 0, 4]

private def q4List : List ℕ :=
  [1, 3, 3, 1, 3, 1, 0, 2]

private lemma ofListMod_q32 : ofListMod 32 q32List = modThirtyTwoNumPoly := by
  simp only [q32List, ofListMod, modThirtyTwoNumPoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    map_ofNat, map_one, map_zero, mul_zero, add_zero]
  ring

private lemma ofListMod_q16 : ofListMod 16 q16List = modSixteenNumPoly := by
  simp only [q16List, ofListMod, modSixteenNumPoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    map_ofNat, map_one, map_zero, mul_zero, add_zero]
  ring

private lemma ofListMod_q8 : ofListMod 8 q8List = modEightNumPoly := by
  simp only [q8List, ofListMod, modEightNumPoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    map_ofNat, map_one, map_zero, mul_zero, add_zero]
  ring

private lemma ofListMod_q4 : ofListMod 4 q4List = modFourNumPoly := by
  simp only [q4List, ofListMod, modFourNumPoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    map_ofNat, map_one, map_zero, mul_zero, add_zero]
  ring

private lemma blockDenPoly_32_parity :
    ∀ b : ℕ, blockDenPoly 32 (2 * b) = blockDenPoly 32 0 ∧
      blockDenPoly 32 (2 * b + 1) = blockDenPoly 32 1
  | 0 => ⟨rfl, rfl⟩
  | b + 1 => by
      have h0 : blockDenPoly 32 (2 * b + 2) = blockDenPoly 32 (2 * b) :=
        blockDenPoly_prime_pow_periodic Nat.prime_two (r := 5) (by omega) (2 * b)
      have h1 : blockDenPoly 32 (2 * b + 1 + 2) = blockDenPoly 32 (2 * b + 1) :=
        blockDenPoly_prime_pow_periodic Nat.prime_two (r := 5) (by omega) (2 * b + 1)
      rw [show 2 * (b + 1) = 2 * b + 2 by omega, h0, (blockDenPoly_32_parity b).1,
        show 2 * b + 2 + 1 = 2 * b + 1 + 2 by omega, h1, (blockDenPoly_32_parity b).2]
      exact ⟨rfl, rfl⟩

private lemma lprodIcc_32_add (f : ℕ → List ℕ) (s n1 : ℕ) :
    ∀ n2 : ℕ, ofListMod 32 (lprodIcc 32 f s (n1 + n2)) =
      ofListMod 32 (lprodIcc 32 f s n1) * ofListMod 32 (lprodIcc 32 f (s + n1) n2)
  | 0 => by simp [lprodIcc, ofListMod]
  | n2 + 1 => by
      rw [Nat.add_succ, lprodIcc, ofListMod_lmulMod, lprodIcc_32_add f s n1 n2, lprodIcc,
        ofListMod_lmulMod, show s + (n1 + n2) = s + n1 + n2 by omega, mul_assoc]

private def q8Mod32 : ℕ → List ℕ
  | 0 => [1, 4, 6, 16, 23, 12, 0, 0, 15, 12, 14, 0, 25, 4, 12, 16]
  | 1 => [1, 4, 14, 12, 27, 8, 14, 4, 21, 4, 8, 0, 12]
  | 2 => [1, 4, 22, 8, 23, 12, 16, 0, 31, 28, 30, 8, 9, 20, 28, 16]
  | 3 => [1, 4, 30, 4, 11, 24, 22, 28, 29, 4, 0, 24, 12, 16, 16]
  | 4 => [1, 4, 6, 0, 23, 12, 16, 0, 15, 12, 14, 16, 25, 4, 28, 16]
  | 5 => [1, 4, 14, 28, 27, 8, 14, 20, 5, 4, 24, 16, 28]
  | 6 => [1, 4, 22, 24, 23, 12, 0, 0, 31, 28, 30, 24, 9, 20, 12, 16]
  | _ => [1, 4, 30, 20, 11, 24, 22, 12, 13, 4, 16, 8, 28, 16, 16]

private def q16Mod32 : ℕ → List ℕ
  | 0 => [1, 8, 28, 16, 18, 16, 20, 16, 15, 24, 0, 0, 12, 0, 8, 0, 15, 24, 28, 16, 18,
      16, 4, 16, 1, 8, 8, 0, 16]
  | 1 => [1, 8, 12, 8, 26, 24, 0, 0, 11, 0, 16, 0, 10, 24, 28, 24, 1, 8, 16, 0, 24, 0,
      0, 0, 16]
  | 2 => [1, 8, 28, 0, 18, 16, 20, 0, 15, 24, 0, 0, 12, 0, 8, 0, 15, 24, 28, 0, 18, 16,
      4, 0, 1, 8, 8, 0, 16]
  | _ => [1, 8, 12, 24, 26, 24, 16, 0, 27, 0, 16, 16, 26, 24, 28, 24, 17, 8, 0, 16, 24,
      0, 0, 0, 16]

private def q24Mod32 : ℕ → List ℕ
  | 0 => [1, 12, 2, 0, 17, 28, 4, 0, 20, 0, 24, 16, 20, 0, 0, 16, 30, 24, 12, 16, 14, 24,
      8, 16, 20, 0, 24, 16, 4, 0, 0, 16, 9, 28, 2, 16, 9, 12, 20, 16, 16]
  | 1 => [1, 12, 26, 20, 29, 0, 30, 20, 6, 16, 26, 20, 1, 24, 18, 28, 22, 16, 6, 28, 17,
      0, 10, 28, 5, 12, 24, 0, 20, 0, 0, 0, 16]
  | 2 => [1, 12, 18, 8, 17, 28, 20, 16, 4, 16, 24, 0, 4, 16, 0, 0, 14, 8, 12, 16, 30, 8,
      8, 0, 4, 16, 24, 0, 20, 16, 0, 0, 25, 12, 18, 8, 25, 28, 4, 16, 16]
  | 3 => [1, 12, 10, 28, 13, 16, 22, 12, 30, 16, 2, 4, 1, 24, 26, 20, 30, 16, 30, 12, 17,
      0, 2, 20, 29, 12, 0, 8, 20, 16, 16, 0, 16]
  | 4 => [1, 12, 2, 16, 17, 28, 20, 0, 20, 0, 24, 16, 20, 0, 0, 16, 30, 24, 12, 16, 14, 24,
      8, 16, 20, 0, 24, 16, 4, 0, 0, 16, 9, 28, 2, 0, 9, 12, 4, 16, 16]
  | 5 => [1, 12, 26, 4, 29, 0, 30, 4, 22, 16, 10, 20, 17, 24, 18, 12, 6, 16, 22, 28, 1, 0,
      10, 12, 21, 12, 8, 16, 4, 0, 0, 0, 16]
  | 6 => [1, 12, 18, 24, 17, 28, 4, 16, 4, 16, 24, 0, 4, 16, 0, 0, 14, 8, 12, 16, 30, 8, 8,
      0, 4, 16, 24, 0, 20, 16, 0, 0, 25, 12, 18, 24, 25, 28, 20, 16, 16]
  | _ => [1, 12, 10, 12, 13, 16, 22, 28, 14, 16, 18, 4, 17, 24, 26, 4, 14, 16, 14, 12, 1,
      0, 2, 4, 13, 12, 16, 24, 4, 16, 16, 0, 16]

private lemma q8Mod32_mul_self (a : ℕ) (ha : a < 8) :
    ofListMod 32 (q8Mod32 a) * ofListMod 32 (q8Mod32 a) = ofListMod 32 (q16Mod32 (a % 4)) := by
  rw [← ofListMod_lmulMod]
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ofListMod_eq_of_lnorm rfl

private lemma q8Mod32_mul_q16 (a : ℕ) (ha : a < 8) :
    ofListMod 32 (q8Mod32 a) * ofListMod 32 (q16Mod32 (a % 4)) = ofListMod 32 (q24Mod32 a) := by
  rw [← ofListMod_lmulMod]
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ofListMod_eq_of_lnorm rfl

private lemma lprodIcc_q8_eq (a s : ℕ)
    (h : lnorm 32 (lprodIcc 32 (lquadFac 32 a) s 8) = q8Mod32 (a % 8)) :
    ofListMod 32 (lprodIcc 32 (lquadFac 32 a) s 8) = ofListMod 32 (q8Mod32 (a % 8)) := by
  rw [← ofListMod_lnorm 32 (lprodIcc 32 (lquadFac 32 a) s 8), h]

private lemma lprodIcc_q16_eq (a : ℕ)
    (h1 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 17 8) = q8Mod32 (a % 8))
    (h2 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 25 8) = q8Mod32 (a % 8)) :
    ofListMod 32 (lprodIcc 32 (lquadFac 32 a) 17 16) = ofListMod 32 (q16Mod32 (a % 4)) := by
  rw [show (16 : ℕ) = 8 + 8 from rfl, lprodIcc_32_add, lprodIcc_q8_eq a 17 h1,
    lprodIcc_q8_eq a 25 h2, q8Mod32_mul_self (a % 8) (Nat.mod_lt a (by omega)),
    show a % 8 % 4 = a % 4 by omega]

private lemma lprodIcc_q24_eq (a : ℕ) (ha : a < 8)
    (h0 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 9 8) = q8Mod32 (a % 8))
    (h1 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 17 8) = q8Mod32 (a % 8))
    (h2 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 25 8) = q8Mod32 (a % 8)) :
    ofListMod 32 (lprodIcc 32 (lquadFac 32 a) 9 24) = ofListMod 32 (q24Mod32 a) := by
  rw [show (24 : ℕ) = 8 + 16 from rfl, lprodIcc_32_add, lprodIcc_q8_eq a 9 h0,
    lprodIcc_q16_eq a h1 h2, Nat.mod_eq_of_lt ha, q8Mod32_mul_q16 a ha]

private def l8Mod32 : ℕ → List ℕ
  | 0 => [0, 16, 28, 28, 17, 28, 28, 16]
  | 1 => [0, 0, 16, 0, 0, 0, 16]
  | 2 => [0, 16, 28, 4, 25, 28, 12, 16]
  | 4 => [0, 16, 28, 12, 17, 28, 12, 16]
  | 5 => [0, 0, 16, 0, 0, 0, 16]
  | 6 => [0, 16, 28, 20, 25, 28, 28, 16]
  | _ => []

private def l16Mod32 : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 16, 0, 8, 24, 1, 24, 8, 0, 16]
  | 2 => [0, 0, 0, 0, 16, 0, 8, 8, 17, 24, 8, 0, 16]
  | _ => []

private lemma l8Mod32_mul_self (a : ℕ) (ha : a < 8) :
    ofListMod 32 (l8Mod32 a) * ofListMod 32 (l8Mod32 a) = ofListMod 32 (l16Mod32 (a % 4)) := by
  rw [← ofListMod_lmulMod]
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ofListMod_eq_of_lnorm rfl

private lemma lprodIcc_l8_eq (a s : ℕ)
    (h : lnorm 32 (lprodIcc 32 (llinFac 32 a) s 8) = l8Mod32 (a % 8)) :
    ofListMod 32 (lprodIcc 32 (llinFac 32 a) s 8) = ofListMod 32 (l8Mod32 (a % 8)) := by
  rw [← ofListMod_lnorm 32 (lprodIcc 32 (llinFac 32 a) s 8), h]

private lemma lprodIcc_l16_eq (a s : ℕ)
    (h1 : lnorm 32 (lprodIcc 32 (llinFac 32 a) s 8) = l8Mod32 (a % 8))
    (h2 : lnorm 32 (lprodIcc 32 (llinFac 32 a) (s + 8) 8) = l8Mod32 (a % 8)) :
    ofListMod 32 (lprodIcc 32 (llinFac 32 a) s 16) = ofListMod 32 (l16Mod32 (a % 4)) := by
  rw [show (16 : ℕ) = 8 + 8 from rfl, lprodIcc_32_add, lprodIcc_l8_eq a s h1,
    lprodIcc_l8_eq a (s + 8) h2, l8Mod32_mul_self (a % 8) (Nat.mod_lt a (by omega)),
    show a % 8 % 4 = a % 4 by omega]

private def den32ZeroList : List ℕ :=
  [1, 16, 24, 0, 20, 0, 24, 0, 2, 0, 24, 0, 4, 0, 8, 0, 15, 16, 0, 0, 8, 0, 16, 0, 28,
    0, 16, 0, 8, 0, 16, 0, 15, 16, 24, 0, 4, 0, 24, 0, 2, 0, 24, 0, 20, 0, 24, 16]

private def den32OneList : List ℕ :=
  [1, 16, 24, 16, 4, 16, 16, 0, 26, 16, 8, 16, 16, 0, 8, 16, 3, 0, 8, 16, 0, 0, 8, 16,
    26, 16, 16, 0, 20, 16, 24, 16, 1, 16, 0, 0, 16]

private lemma blockDenPoly_32_zero_eq : blockDenPoly 32 0 = ofListMod 32 den32ZeroList := by
  have hqA : ofListMod 32 (lprodIcc 32 (lquadFac 32 0) 1 16) = ofListMod 32 (q16Mod32 0) := by
    rw [show (16 : ℕ) = 8 + 8 from rfl, lprodIcc_32_add, lprodIcc_q8_eq 0 1 rfl,
      lprodIcc_q8_eq 0 9 rfl]
    exact q8Mod32_mul_self 0 (by omega)
  have hqB : ofListMod 32 (lprodIcc 32 (lquadFac 32 0) 17 16) = ofListMod 32 (q16Mod32 0) :=
    lprodIcc_q16_eq 0 rfl rfl
  have hl1 : ofListMod 32 (lprodIcc 32 (llinFac 32 0) 1 16) = ofListMod 32 (l16Mod32 0) :=
    lprodIcc_l16_eq 0 1 rfl rfl
  have hl2 : ofListMod 32 (lprodIcc 32 (llinFac 32 0) 17 16) = ofListMod 32 (l16Mod32 0) :=
    lprodIcc_l16_eq 0 17 rfl rfl
  rw [← ofListMod_lblockDen 32 0 (by omega), lblockDen, ofListMod_lsubMod 32 (by omega),
    ofListMod_lshift, show (32 : ℕ) = 16 + 16 from rfl, lprodIcc_32_add, lprodIcc_32_add]
  change ofListMod 32 (lprodIcc 32 (lquadFac 32 0) 1 16) *
      ofListMod 32 (lprodIcc 32 (lquadFac 32 0) 17 16) -
    Polynomial.X ^ 32 *
      (ofListMod 32 (lprodIcc 32 (llinFac 32 0) 1 16) *
        ofListMod 32 (lprodIcc 32 (llinFac 32 0) 17 16)) = ofListMod 32 den32ZeroList
  rw [hqA, hqB, hl1, hl2, ← ofListMod_lmulMod, ← ofListMod_lmulMod, ← ofListMod_lshift,
    ← ofListMod_lsubMod 32 (by omega)]
  exact ofListMod_eq_of_lnorm rfl

private lemma blockDenPoly_32_one_eq : blockDenPoly 32 1 = ofListMod 32 den32OneList := by
  have hqA : ofListMod 32 (lprodIcc 32 (lquadFac 32 1) 1 16) = ofListMod 32 (q16Mod32 1) := by
    rw [show (16 : ℕ) = 8 + 8 from rfl, lprodIcc_32_add, lprodIcc_q8_eq 1 1 rfl,
      lprodIcc_q8_eq 1 9 rfl]
    exact q8Mod32_mul_self 1 (by omega)
  have hqB : ofListMod 32 (lprodIcc 32 (lquadFac 32 1) 17 16) = ofListMod 32 (q16Mod32 1) :=
    lprodIcc_q16_eq 1 rfl rfl
  have hl1 : ofListMod 32 (lprodIcc 32 (llinFac 32 1) 1 16) = 0 :=
    lprodIcc_l16_eq 1 1 rfl rfl
  rw [← ofListMod_lblockDen 32 1 (by omega), lblockDen, ofListMod_lsubMod 32 (by omega),
    ofListMod_lshift, show (32 : ℕ) = 16 + 16 from rfl, lprodIcc_32_add, lprodIcc_32_add]
  change ofListMod 32 (lprodIcc 32 (lquadFac 32 1) 1 16) *
      ofListMod 32 (lprodIcc 32 (lquadFac 32 1) 17 16) -
    Polynomial.X ^ 32 *
      (ofListMod 32 (lprodIcc 32 (llinFac 32 1) 1 16) *
        ofListMod 32 (lprodIcc 32 (llinFac 32 1) 17 16)) = ofListMod 32 den32OneList
  rw [hqA, hqB, hl1, zero_mul, mul_zero, sub_zero, ← ofListMod_lmulMod]
  exact ofListMod_eq_of_lnorm rfl

private def bnum32Tab : ℕ → List ℕ
  | 0 => [1, 16, 24, 0, 20, 0, 24, 0, 2, 0, 24, 0, 4, 0, 8, 0, 15, 16, 0, 0, 8, 0, 16, 0,
      28, 0, 16, 0, 8, 0, 16, 0, 15, 16, 24, 0, 4, 0, 24, 0, 2, 0, 24, 0, 20, 0, 8, 0, 1,
      16, 16]
  | 1 => [0, 1, 16, 23, 1, 28, 23, 13, 12, 1, 29, 26, 1, 5, 10, 25, 21, 5, 9, 26, 21, 1,
      10, 29, 17, 28, 29, 7, 12, 1, 23, 16, 1, 0, 16, 0, 16]
  | 2 => [0, 0, 2, 31, 27, 2, 12, 17, 9, 8, 2, 13, 9, 2, 0, 3, 19, 28, 12, 22, 30, 4, 8,
      26, 10, 0, 20, 10, 2, 20, 16, 22, 22, 8, 10, 11, 23, 26, 12, 5, 29, 24, 10, 25, 5,
      10, 16, 23, 7, 28, 8, 16]
  | 3 => [0, 0, 0, 6, 22, 0, 0, 10, 18, 18, 22, 20, 24, 6, 2, 18, 30, 4, 4, 20, 12, 22, 2,
      10, 22, 4, 20, 6, 30, 30, 26, 0, 4, 26, 6, 0, 20, 24, 8, 0, 16]
  | 4 => [0, 0, 0, 0, 24, 10, 17, 30, 11, 20, 2, 8, 6, 30, 9, 2, 19, 28, 16, 16, 24, 4, 2,
      12, 22, 8, 12, 16, 4, 28, 26, 4, 30, 24, 8, 0, 0, 18, 13, 22, 31, 4, 2, 8, 6, 6, 29,
      26, 15, 12, 24, 16]
  | 5 => [0, 0, 0, 0, 0, 24, 12, 16, 28, 12, 4, 4, 12, 4, 0, 4, 16, 16, 4, 16, 12, 28, 16,
      4, 0, 0, 20, 0, 12, 20, 4, 20, 20, 20, 0, 12, 16, 24, 0, 16]
  | 6 => [0, 0, 0, 0, 0, 0, 16, 12, 0, 17, 7, 5, 19, 19, 29, 3, 9, 12, 28, 20, 12, 28, 4,
      4, 20, 30, 18, 22, 26, 10, 22, 26, 30, 4, 12, 4, 28, 12, 4, 24, 4, 25, 31, 13, 11,
      27, 21, 27, 1, 8]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 16, 16, 16, 16]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 28, 12, 25, 16, 10, 4, 25, 8, 0, 0, 4, 16, 24, 0,
      20, 16, 24, 24, 14, 16, 28, 8, 30, 0, 0, 0, 20, 16, 24, 0, 4, 0, 12, 28, 1, 0, 10,
      20, 17, 24]
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 16, 16, 0, 16, 16, 0, 0, 16, 16, 0, 0,
      16, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 16, 16, 0, 16]
  | 10 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 28, 26, 3, 31, 12, 0, 16, 0, 8, 16, 12,
      28, 8, 8, 16, 0, 0, 20, 10, 18, 0, 8, 0, 0, 24, 0, 28, 12, 24, 24, 16, 24, 4, 2, 11,
      7, 20, 24, 16]
  | 12 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 28, 14, 5, 22, 13, 30, 13, 26,
      5, 26, 17, 22, 17, 14, 17, 10, 17, 6, 7, 2, 7, 10, 7, 30, 15, 14, 27, 2, 27, 10, 27,
      22, 31, 4, 8, 16]
  | 14 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 24, 0, 1, 15, 27,
      13, 14, 18, 26, 30, 11, 5, 1, 7, 20, 12, 20, 20, 7, 9, 13, 11, 30, 2, 26, 14, 13, 3,
      23, 1, 16, 16]
  | 16 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 8, 24, 1, 0,
      20, 0, 18, 0, 28, 24, 15, 0, 24, 0, 12, 0, 0, 8, 15, 0, 4, 0, 18, 0, 28, 8, 1, 0, 16]
  | 18 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 8, 2,
      7, 3, 14, 28, 19, 11, 4, 4, 14, 6, 4, 16, 30, 14, 24, 2, 27, 23, 30, 4, 31, 7, 12, 8,
      16]
  | 20 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16,
      16, 0, 18, 25, 14, 7, 8, 20, 4, 12, 16, 6, 0, 2, 28, 28, 28, 28, 30, 9, 18, 15, 28,
      24, 16]
  | 22 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 16, 0, 4, 0, 1, 23, 25, 7, 29, 3, 5, 3, 11, 5, 11, 21, 15, 1, 19, 1, 24]
  | 24 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 16, 16, 4, 4, 9, 0, 22, 4, 15, 8, 8, 28, 7, 0, 30, 28, 17, 8]
  | 26 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 16, 8, 4, 26, 27, 23, 8, 16, 10, 2, 24, 22, 19, 7, 4, 24, 16]
  | 28 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 24, 4, 22, 29, 6, 9, 2, 7, 14, 31, 20, 8, 16]
  | 30 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 1, 15, 15, 1, 0, 16]
  | _ => []

private def hq32Tab : ℕ → List ℕ
  | 0 => [1, 4, 6, 16, 23, 12, 0, 0, 15, 12, 14, 0, 25, 4, 12, 16]
  | 1 => [1, 4, 13, 9, 17, 9, 28, 13, 16, 28, 0, 12]
  | 2 => [2, 7, 3, 16, 28, 26, 26, 12, 30, 7, 11, 12, 28, 16]
  | 3 => [6, 14, 28, 28, 12, 4, 10, 30, 24, 4, 16, 16]
  | 4 => [24, 10, 9, 30, 25, 18, 7, 30, 11, 0, 28, 16]
  | 5 => [24, 12, 16, 4, 20, 16, 12, 16, 8]
  | 6 => [16, 12, 16, 25, 11, 19, 17, 16, 12, 16]
  | 7 => [16, 16, 16, 16, 16, 16, 16, 16]
  | 8 => [0, 16, 28, 12, 9, 24, 22, 12, 31, 0, 24, 20, 23, 8, 30, 20, 17, 16, 24, 0, 16]
  | 9 => [0, 0, 16, 0, 16, 16, 0, 16, 16, 0, 16, 16, 0, 16]
  | 10 => [0, 0, 8, 28, 26, 3, 31, 8, 8, 10, 18, 0, 22, 11, 31, 4, 0, 0, 16]
  | 12 => [0, 0, 0, 8, 28, 14, 5, 22, 25, 2, 23, 14, 7, 28, 0, 16, 16]
  | 14 => [0, 0, 0, 16, 16, 24, 0, 1, 7, 23, 17, 0, 24, 16, 16]
  | 24 => [0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 4, 20, 17, 20, 4, 16, 16]
  | 26 => [0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 4, 12, 9, 20, 20, 16, 16]
  | 28 => [0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 4, 4, 17, 20, 20, 16, 16]
  | 30 => [0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 4, 28, 9, 20, 4, 16, 16]
  | _ => []

private lemma bnum32_lt8 (a : ℕ) (ha : a < 8)
    (h0 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 9 8) = q8Mod32 (a % 8))
    (h1 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 17 8) = q8Mod32 (a % 8))
    (h2 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 25 8) = q8Mod32 (a % 8))
    (h3 : lnorm 32 (lmulMod 32 (lprodIcc 32 (llinFac 32 a) 1 a)
      (lprodIcc 32 (lquadFac 32 a) (a + 1) (8 - a))) = hq32Tab a)
    (h4 : lnorm 32 (lshift a (lmulMod 32 (hq32Tab a) (q24Mod32 a))) = bnum32Tab a) :
    blockNumPoly 32 a = ofListMod 32 (bnum32Tab a) := by
  have ht := lprodIcc_q24_eq a ha h0 h1 h2
  set L := lprodIcc 32 (llinFac 32 a) 1 a
  set Q := lprodIcc 32 (lquadFac 32 a) (a + 1) (8 - a)
  have hLQ : ofListMod 32 L * ofListMod 32 Q = ofListMod 32 (hq32Tab a) := by
    rw [← ofListMod_lmulMod, ← ofListMod_lnorm 32 (lmulMod 32 L Q), h3]
  rw [← ofListMod_lblockNum 32 a (by omega) (by omega), lblockNum, ofListMod_lshift,
    ofListMod_lmulMod, show 32 - a = (8 - a) + 24 by omega, lprodIcc_32_add,
    show a + 1 + (8 - a) = 9 by omega, ht, ← mul_assoc (ofListMod 32 L), hLQ,
    ← ofListMod_lmulMod, ← ofListMod_lshift, ← ofListMod_lnorm 32 (lshift a _), h4]

private lemma bnum32_8_to_15 (a : ℕ) (ha1 : 8 ≤ a) (ha2 : a < 16)
    (hl : lnorm 32 (lprodIcc 32 (llinFac 32 a) 1 8) = l8Mod32 (a % 8))
    (h1 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 17 8) = q8Mod32 (a % 8))
    (h2 : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 25 8) = q8Mod32 (a % 8))
    (h3 : lnorm 32 (lmulMod 32
      (lmulMod 32 (l8Mod32 (a % 8)) (lprodIcc 32 (llinFac 32 a) 9 (a - 8)))
      (lprodIcc 32 (lquadFac 32 a) (a + 1) (16 - a))) = hq32Tab a)
    (h4 : lnorm 32 (lshift a (lmulMod 32 (hq32Tab a) (q16Mod32 (a % 4)))) = bnum32Tab a) :
    blockNumPoly 32 a = ofListMod 32 (bnum32Tab a) := by
  have ht := lprodIcc_q16_eq a h1 h2
  have hlin : ofListMod 32 (lprodIcc 32 (llinFac 32 a) 1 a) =
      ofListMod 32 (lmulMod 32 (l8Mod32 (a % 8)) (lprodIcc 32 (llinFac 32 a) 9 (a - 8))) := by
    have hsp := lprodIcc_32_add (llinFac 32 a) 1 8 (a - 8)
    rw [show 8 + (a - 8) = a by omega] at hsp
    rw [hsp, lprodIcc_l8_eq a 1 hl, ofListMod_lmulMod]
  set Q := lprodIcc 32 (lquadFac 32 a) (a + 1) (16 - a)
  have hLQ : ofListMod 32 (lprodIcc 32 (llinFac 32 a) 1 a) * ofListMod 32 Q =
      ofListMod 32 (hq32Tab a) := by
    rw [hlin, ← ofListMod_lmulMod, ← ofListMod_lnorm 32, h3]
  rw [← ofListMod_lblockNum 32 a (by omega) (by omega), lblockNum, ofListMod_lshift,
    ofListMod_lmulMod, show 32 - a = (16 - a) + 16 by omega, lprodIcc_32_add,
    show a + 1 + (16 - a) = 17 by omega, ht,
    ← mul_assoc (ofListMod 32 (lprodIcc 32 (llinFac 32 a) 1 a)), hLQ,
    ← ofListMod_lmulMod, ← ofListMod_lshift, ← ofListMod_lnorm 32 (lshift a _), h4]

private lemma bnum32_16_to_22 (a : ℕ) (ha1 : 16 ≤ a) (ha2 : a < 24)
    (hl1 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 1 8) = l8Mod32 (a % 8))
    (hl2 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 9 8) = l8Mod32 (a % 8))
    (hq : lnorm 32 (lprodIcc 32 (lquadFac 32 a) 25 8) = q8Mod32 (a % 8))
    (h4 : lnorm 32 (lshift a
      (lmulMod 32
        (lmulMod 32 (l16Mod32 (a % 4)) (lprodIcc 32 (llinFac 32 a) 17 (a - 16)))
        (lmulMod 32 (lprodIcc 32 (lquadFac 32 a) (a + 1) (24 - a)) (q8Mod32 (a % 8))))) =
      bnum32Tab a) :
    blockNumPoly 32 a = ofListMod 32 (bnum32Tab a) := by
  have hlin : ofListMod 32 (lprodIcc 32 (llinFac 32 a) 1 a) =
      ofListMod 32 (lmulMod 32 (l16Mod32 (a % 4)) (lprodIcc 32 (llinFac 32 a) 17 (a - 16))) := by
    have hsp := lprodIcc_32_add (llinFac 32 a) 1 16 (a - 16)
    rw [show 16 + (a - 16) = a by omega] at hsp
    rw [hsp, lprodIcc_l16_eq a 1 hl1 hl2, ofListMod_lmulMod]
  have hquad : ofListMod 32 (lprodIcc 32 (lquadFac 32 a) (a + 1) (32 - a)) =
      ofListMod 32 (lmulMod 32 (lprodIcc 32 (lquadFac 32 a) (a + 1) (24 - a))
        (q8Mod32 (a % 8))) := by
    rw [show 32 - a = (24 - a) + 8 by omega, lprodIcc_32_add,
      show a + 1 + (24 - a) = 25 by omega, lprodIcc_q8_eq a 25 hq, ofListMod_lmulMod]
  rw [← ofListMod_lblockNum 32 a (by omega) (by omega), lblockNum, ofListMod_lshift,
    ofListMod_lmulMod, hlin, hquad, ← ofListMod_lmulMod, ← ofListMod_lshift,
    ← ofListMod_lnorm 32 (lshift a _), h4]

private lemma bnum32_24_to_30 (a : ℕ) (ha1 : 24 ≤ a) (ha2 : a ≤ 32)
    (hl1 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 1 8) = l8Mod32 (a % 8))
    (hl2 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 9 8) = l8Mod32 (a % 8))
    (hl3 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 17 8) = l8Mod32 (a % 8))
    (h24 : lnorm 32 (lmulMod 32 (l16Mod32 (a % 4)) (l8Mod32 (a % 8))) = hq32Tab a)
    (h4 : lnorm 32 (lshift a
      (lmulMod 32
        (lmulMod 32 (hq32Tab a) (lprodIcc 32 (llinFac 32 a) 25 (a - 24)))
        (lprodIcc 32 (lquadFac 32 a) (a + 1) (32 - a)))) = bnum32Tab a) :
    blockNumPoly 32 a = ofListMod 32 (bnum32Tab a) := by
  have hlin : ofListMod 32 (lprodIcc 32 (llinFac 32 a) 1 a) =
      ofListMod 32 (lmulMod 32 (hq32Tab a) (lprodIcc 32 (llinFac 32 a) 25 (a - 24))) := by
    have hsp1 := lprodIcc_32_add (llinFac 32 a) 1 16 (8 + (a - 24))
    rw [show 16 + (8 + (a - 24)) = a by omega] at hsp1
    rw [hsp1, lprodIcc_32_add, lprodIcc_l16_eq a 1 hl1 hl2, lprodIcc_l8_eq a 17 hl3, ← mul_assoc,
      ← ofListMod_lmulMod, ← ofListMod_lnorm 32 (lmulMod 32 (l16Mod32 _) _), h24,
      ofListMod_lmulMod]
  rw [← ofListMod_lblockNum 32 a (by omega) ha2, lblockNum, ofListMod_lshift,
    ofListMod_lmulMod, hlin, ← ofListMod_lmulMod, ← ofListMod_lshift,
    ← ofListMod_lnorm 32 (lshift a _), h4]

private lemma bnum32_odd_ge16 (a : ℕ) (ha1 : 16 ≤ a) (ha2 : a ≤ 32) (hodd : a % 2 = 1)
    (hl1 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 1 8) = l8Mod32 (a % 8))
    (hl2 : lnorm 32 (lprodIcc 32 (llinFac 32 a) 9 8) = l8Mod32 (a % 8)) :
    blockNumPoly 32 a = 0 := by
  have h16 := lprodIcc_l16_eq a 1 hl1 hl2
  have hz : ofListMod 32 (l16Mod32 (a % 4)) = 0 := by
    have hc : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases hc with h | h <;> rw [h] <;> rfl
  rw [← ofListMod_lblockNum 32 a (by omega) ha2, lblockNum, ofListMod_lshift, ofListMod_lmulMod]
  have hlin : ofListMod 32 (lprodIcc 32 (llinFac 32 a) 1 a) = 0 := by
    have hsp := lprodIcc_32_add (llinFac 32 a) 1 16 (a - 16)
    rw [show 16 + (a - 16) = a by omega] at hsp
    rw [hsp, h16, hz, zero_mul]
  rw [hlin, zero_mul, mul_zero]

private def bn32EvenList : List ℕ :=
  [1, 16, 26, 31, 7, 12, 5, 27, 22, 29, 31, 6, 7, 31, 18, 23, 18, 6, 13, 24, 11, 27,
    10, 19, 19, 14, 11, 31, 26, 19, 7, 14, 26, 11, 28, 4, 28, 6, 22, 28, 24, 30, 0,
    20, 24, 12, 8, 16]

private def bn32OddList : List ℕ :=
  [0, 1, 16, 29, 23, 20, 3, 23, 10, 15, 7, 2, 5, 31, 28, 31, 3, 25, 1, 14, 13, 19, 12,
    27, 7, 0, 21, 29, 22, 19, 5, 4, 9, 30, 22, 12, 20, 0, 8, 16, 16]

private lemma bnum32_even_small :
    (blockNumPoly 32 0 + blockNumPoly 32 2 + blockNumPoly 32 4 + blockNumPoly 32 6) +
        (blockNumPoly 32 8 + blockNumPoly 32 10 + blockNumPoly 32 12 + blockNumPoly 32 14) =
      ofListMod 32
        (laddMod 32
          (laddMod 32 (laddMod 32 (bnum32Tab 0) (bnum32Tab 2))
            (laddMod 32 (bnum32Tab 4) (bnum32Tab 6)))
          (laddMod 32 (laddMod 32 (bnum32Tab 8) (bnum32Tab 10))
            (laddMod 32 (bnum32Tab 12) (bnum32Tab 14)))) := by
  have h0 := bnum32_lt8 0 (by omega) rfl rfl rfl rfl rfl
  have h2 := bnum32_lt8 2 (by omega) rfl rfl rfl rfl rfl
  have h4 := bnum32_lt8 4 (by omega) rfl rfl rfl rfl rfl
  have h6 := bnum32_lt8 6 (by omega) rfl rfl rfl rfl rfl
  have h8 := bnum32_8_to_15 8 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h10 := bnum32_8_to_15 10 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h12 := bnum32_8_to_15 12 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h14 := bnum32_8_to_15 14 (by omega) (by omega) rfl rfl rfl rfl rfl
  simp only [ofListMod_laddMod, h0, h2, h4, h6, h8, h10, h12, h14]
  ring

private lemma sum_blockNumPoly_32_even_eq :
    ((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b)) = ofListMod 32 bn32EvenList := by
  have h16 : blockNumPoly 32 16 = ofListMod 32 (bnum32Tab 16) := by
    rw [← ofListMod_lblockNum 32 16 (by omega) (by omega), lblockNum, ofListMod_lshift,
      ofListMod_lmulMod, lprodIcc_l16_eq 16 1 rfl rfl, lprodIcc_q16_eq 16 rfl rfl,
      ← ofListMod_lmulMod, ← ofListMod_lshift]
    exact ofListMod_eq_of_lnorm rfl
  have h18 : blockNumPoly 32 18 = ofListMod 32 (bnum32Tab 18) := by
    have hl : ofListMod 32 (lprodIcc 32 (llinFac 32 18) 1 18) =
        ofListMod 32 [0, 0, 0, 0, 0, 16, 16, 24, 10, 5, 10, 24, 16, 16] := by
      rw [show (18 : ℕ) = 16 + 2 from rfl, lprodIcc_32_add, lprodIcc_l16_eq 18 1 rfl rfl,
        ← ofListMod_lmulMod]
      exact ofListMod_eq_of_lnorm rfl
    have hq : ofListMod 32 (lprodIcc 32 (lquadFac 32 18) 19 14) =
        ofListMod 32
          [1, 5, 24, 26, 1, 9, 18, 4, 10, 26, 8, 12, 10, 10, 12, 0, 13, 1, 16, 10, 21, 13,
            18, 12, 8] := by
      rw [show (14 : ℕ) = 6 + 8 from rfl, lprodIcc_32_add, lprodIcc_q8_eq 18 25 rfl,
        ← ofListMod_lmulMod]
      exact ofListMod_eq_of_lnorm rfl
    rw [← ofListMod_lblockNum 32 18 (by omega) (by omega), lblockNum, ofListMod_lshift,
      ofListMod_lmulMod, hl, hq, ← ofListMod_lmulMod, ← ofListMod_lshift]
    exact ofListMod_eq_of_lnorm rfl
  have h20 := bnum32_16_to_22 20 (by omega) (by omega) rfl rfl rfl rfl
  have h22 := bnum32_16_to_22 22 (by omega) (by omega) rfl rfl rfl rfl
  have h24 : blockNumPoly 32 24 = ofListMod 32 (bnum32Tab 24) := by
    rw [← ofListMod_lblockNum 32 24 (by omega) (by omega), lblockNum, ofListMod_lshift,
      ofListMod_lmulMod, show (24 : ℕ) = 16 + 8 from rfl, lprodIcc_32_add,
      lprodIcc_l16_eq 24 1 rfl rfl, lprodIcc_l8_eq 24 17 rfl, lprodIcc_q8_eq 24 25 rfl,
      ← ofListMod_lmulMod, ← ofListMod_lmulMod, ← ofListMod_lshift]
    exact ofListMod_eq_of_lnorm rfl
  have h26 := bnum32_24_to_30 26 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h28 := bnum32_24_to_30 28 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h30 := bnum32_24_to_30 30 (by omega) (by omega) rfl rfl rfl rfl rfl
  have hsum4 : ((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b)) =
      ((blockNumPoly 32 0 + blockNumPoly 32 2 + blockNumPoly 32 4 + blockNumPoly 32 6) +
        (blockNumPoly 32 8 + blockNumPoly 32 10 + blockNumPoly 32 12 + blockNumPoly 32 14)) +
        ((blockNumPoly 32 16 + blockNumPoly 32 18) + (blockNumPoly 32 20 + blockNumPoly 32 22)) +
        (blockNumPoly 32 24 + blockNumPoly 32 26 +
          (blockNumPoly 32 28 + blockNumPoly 32 30)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  rw [hsum4, bnum32_even_small, h16, h18, h20, h22, h24, h26, h28, h30]
  simp only [← ofListMod_laddMod]
  exact ofListMod_eq_of_lnorm rfl

private lemma sum_blockNumPoly_32_odd_eq :
    ((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b + 1)) = ofListMod 32 bn32OddList := by
  have h1 := bnum32_lt8 1 (by omega) rfl rfl rfl rfl rfl
  have h3 := bnum32_lt8 3 (by omega) rfl rfl rfl rfl rfl
  have h5 := bnum32_lt8 5 (by omega) rfl rfl rfl rfl rfl
  have h7 := bnum32_lt8 7 (by omega) rfl rfl rfl rfl rfl
  have h9 := bnum32_8_to_15 9 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h11 := bnum32_8_to_15 11 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h13 := bnum32_8_to_15 13 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h15 := bnum32_8_to_15 15 (by omega) (by omega) rfl rfl rfl rfl rfl
  have h17 := bnum32_odd_ge16 17 (by omega) (by omega) rfl rfl rfl
  have h19 := bnum32_odd_ge16 19 (by omega) (by omega) rfl rfl rfl
  have h21 := bnum32_odd_ge16 21 (by omega) (by omega) rfl rfl rfl
  have h23 := bnum32_odd_ge16 23 (by omega) (by omega) rfl rfl rfl
  have h25 := bnum32_odd_ge16 25 (by omega) (by omega) rfl rfl rfl
  have h27 := bnum32_odd_ge16 27 (by omega) (by omega) rfl rfl rfl
  have h29 := bnum32_odd_ge16 29 (by omega) (by omega) rfl rfl rfl
  have h31 := bnum32_odd_ge16 31 (by omega) (by omega) rfl rfl rfl
  have hz : ofListMod 32 (bnum32Tab 11) = 0 := rfl
  have hz2 : ofListMod 32 (bnum32Tab 13) = 0 := rfl
  have hz3 : ofListMod 32 (bnum32Tab 15) = 0 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h1, h3, h5, h7, h9, h11,
    h13, h15, h17, h19, h21, h23, h25, h27, h29, h31, hz, hz2, hz3, add_zero, ← ofListMod_laddMod]
  exact ofListMod_eq_of_lnorm rfl

/-- Explicit modulo-`32` cyclotomic rationality: `(1 + x + x^2)^5 * A(x) = modThirtyTwoNumPoly`
in `(ZMod 32)[[x]]`. -/
theorem ogfMod_thirtyTwo_rational :
    ((cyclotomicThree (ZMod 32) ^ 5 : Polynomial (ZMod 32)) : PowerSeries (ZMod 32)) *
        ogfMod 32 =
      (modThirtyTwoNumPoly : PowerSeries (ZMod 32)) := by
  have hpart : ogfMod 32 =
      ((Finset.range 16).sum fun b => blockSeries 32 (2 * b)) +
        ((Finset.range 16).sum fun b => blockSeries 32 (2 * b + 1)) := by
    rw [ogfMod_eq_sum_blockSeries (by omega : 1 ≤ 32)]
    have hbij : ∀ s : ℕ, (Finset.range (2 * s)).sum (blockSeries 32) =
        ((Finset.range s).sum fun b => blockSeries 32 (2 * b)) +
          ((Finset.range s).sum fun b => blockSeries 32 (2 * b + 1)) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    exact hbij 16
  let qevL : List ℕ :=
    [1, 5, 17, 7, 25, 19, 7, 13, 19, 21, 7, 29, 24, 14, 20, 4, 0, 8, 16, 16]
  let qodL : List ℕ :=
    [0, 1, 5, 20, 14, 19, 5, 18, 18, 15, 13, 16, 6, 16, 12, 24, 8, 0, 16]
  have hev_id : cyclotomicThree (ZMod 32) ^ 5 *
      ((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b)) =
      ofListMod 32 qevL * blockDenPoly 32 0 := by
    rw [sum_blockNumPoly_32_even_eq, blockDenPoly_32_zero_eq, ← ofListMod_cyclotomicThree 32,
      ← ofListMod_lpowMod, ← ofListMod_lmulMod, ← ofListMod_lmulMod]
    exact ofListMod_eq_of_leq2 rfl rfl rfl rfl
  have hod_id : cyclotomicThree (ZMod 32) ^ 5 *
      ((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b + 1)) =
      ofListMod 32 qodL * blockDenPoly 32 1 := by
    rw [sum_blockNumPoly_32_odd_eq, blockDenPoly_32_one_eq, ← ofListMod_cyclotomicThree 32,
      ← ofListMod_lpowMod, ← ofListMod_lmulMod, ← ofListMod_lmulMod]
    exact ofListMod_eq_of_leq2 rfl rfl rfl rfl
  have hev_den : (blockDenPoly 32 0 : PowerSeries (ZMod 32)) *
      ((Finset.range 16).sum fun b => blockSeries 32 (2 * b)) =
      (((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b) : Polynomial (ZMod 32)) :
        PowerSeries (ZMod 32)) := by
    rw [Finset.mul_sum, poly_coe_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [← (blockDenPoly_32_parity b).1]
    exact blockDenPoly_mul_blockSeries (by omega) (by have := Finset.mem_range.mp hb; omega)
  have hod_den : (blockDenPoly 32 1 : PowerSeries (ZMod 32)) *
      ((Finset.range 16).sum fun b => blockSeries 32 (2 * b + 1)) =
      (((Finset.range 16).sum fun b => blockNumPoly 32 (2 * b + 1) : Polynomial (ZMod 32)) :
        PowerSeries (ZMod 32)) := by
    rw [Finset.mul_sum, poly_coe_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [← (blockDenPoly_32_parity b).2]
    exact blockDenPoly_mul_blockSeries (by omega) (by have := Finset.mem_range.mp hb; omega)
  set P5 : PowerSeries (ZMod 32) :=
    ((cyclotomicThree (ZMod 32) ^ 5 : Polynomial (ZMod 32)) : PowerSeries (ZMod 32))
  have hblk : ∀ (j : ℕ) (S : PowerSeries (ZMod 32)) (U Q : Polynomial (ZMod 32)),
      (blockDenPoly 32 j : PowerSeries (ZMod 32)) * S = (U : PowerSeries (ZMod 32)) →
      cyclotomicThree (ZMod 32) ^ 5 * U = Q * blockDenPoly 32 j →
      P5 * S = (Q : PowerSeries (ZMod 32)) := by
    intro j S U Q hS hQ
    have hu : PowerSeries.coeff 0 (blockDenPoly 32 j : PowerSeries (ZMod 32)) = 1 := by
      rw [poly_coe_coeff_zero, coeff_blockDenPoly_zero (by omega) j]
    apply eq_of_mul_left_coeff_zero_one hu
    calc
      (blockDenPoly 32 j : PowerSeries (ZMod 32)) * (P5 * S)
          = P5 * ((blockDenPoly 32 j : PowerSeries (ZMod 32)) * S) := by ring
      _ = ((cyclotomicThree (ZMod 32) ^ 5 * U : Polynomial (ZMod 32)) :
            PowerSeries (ZMod 32)) := by rw [hS, Polynomial.coe_mul]
      _ = ((Q * blockDenPoly 32 j : Polynomial (ZMod 32)) : PowerSeries (ZMod 32)) := by rw [hQ]
      _ = (blockDenPoly 32 j : PowerSeries (ZMod 32)) * (Q : PowerSeries (ZMod 32)) := by
            rw [Polynomial.coe_mul, mul_comm]
  have hqsum : ofListMod 32 qevL + ofListMod 32 qodL = modThirtyTwoNumPoly := by
    rw [← ofListMod_laddMod, ← ofListMod_q32]
    exact ofListMod_eq_of_lnorm rfl
  rw [hpart, mul_add, hblk 0 _ _ _ hev_den hev_id, hblk 1 _ _ _ hod_den hod_id,
    ← Polynomial.coe_add, hqsum]

/-- Explicit modulo-`16` cyclotomic rationality: `(1 + x + x^2)^3 * A(x) = modSixteenNumPoly`
in `(ZMod 16)[[x]]`. -/
theorem ogfMod_sixteen_rational :
    ((cyclotomicThree (ZMod 16) ^ 3 : Polynomial (ZMod 16)) : PowerSeries (ZMod 16)) *
        ogfMod 16 =
      (modSixteenNumPoly : PowerSeries (ZMod 16)) := by
  have hd : 16 ∣ 32 := by norm_num
  have hm := congrArg (PowerSeries.map (ZMod.castHom hd (ZMod 16))) ogfMod_thirtyTwo_rational
  rw [map_mul, zmod_castHom_ogfMod hd, map_poly_coe_powerSeries, map_poly_coe_powerSeries,
    Polynomial.map_pow, zmod_castHom_cyclotomicThree hd, ← ofListMod_q32, map_ofListMod hd] at hm
  have hnum : ofListMod 16 q32List = cyclotomicThree (ZMod 16) ^ 2 * modSixteenNumPoly := by
    rw [← ofListMod_cyclotomicThree 16, ← ofListMod_lpowMod, ← ofListMod_q16, ← ofListMod_lmulMod]
    exact ofListMod_eq_of_lnorm rfl
  rw [hnum, show (5 : ℕ) = 2 + 3 by omega, pow_add, Polynomial.coe_mul, Polynomial.coe_mul,
    mul_assoc] at hm
  have hu : PowerSeries.coeff 0
      ((cyclotomicThree (ZMod 16) ^ 2 : Polynomial (ZMod 16)) : PowerSeries (ZMod 16)) = 1 := by
    rw [poly_coe_coeff_zero, coeff_zero_cyclotomicThree_pow]
  exact eq_of_mul_left_coeff_zero_one hu hm

/-- Explicit modulo-`8` cyclotomic rationality: `(1 + x + x^2)^3 * A(x) = modEightNumPoly`
in `(ZMod 8)[[x]]`. -/
theorem ogfMod_eight_rational :
    ((cyclotomicThree (ZMod 8) ^ 3 : Polynomial (ZMod 8)) : PowerSeries (ZMod 8)) * ogfMod 8 =
      (modEightNumPoly : PowerSeries (ZMod 8)) := by
  have hd : 8 ∣ 16 := by norm_num
  have hm := congrArg (PowerSeries.map (ZMod.castHom hd (ZMod 8))) ogfMod_sixteen_rational
  rw [map_mul, zmod_castHom_ogfMod hd, map_poly_coe_powerSeries, map_poly_coe_powerSeries,
    Polynomial.map_pow, zmod_castHom_cyclotomicThree hd, ← ofListMod_q16, map_ofListMod hd] at hm
  have hnum : ofListMod 8 q16List = modEightNumPoly := by
    rw [← ofListMod_q8]
    exact ofListMod_eq_of_lnorm rfl
  rwa [hnum] at hm

/-- Explicit modulo-`4` cyclotomic rationality: `(1 + x + x^2)^2 * A(x) = modFourNumPoly`
in `(ZMod 4)[[x]]`. -/
theorem ogfMod_four_rational :
    ((cyclotomicThree (ZMod 4) ^ 2 : Polynomial (ZMod 4)) : PowerSeries (ZMod 4)) * ogfMod 4 =
      (modFourNumPoly : PowerSeries (ZMod 4)) := by
  have hd : 4 ∣ 8 := by norm_num
  have hm := congrArg (PowerSeries.map (ZMod.castHom hd (ZMod 4))) ogfMod_eight_rational
  rw [map_mul, zmod_castHom_ogfMod hd, map_poly_coe_powerSeries, map_poly_coe_powerSeries,
    Polynomial.map_pow, zmod_castHom_cyclotomicThree hd, ← ofListMod_q8, map_ofListMod hd] at hm
  have hnum : ofListMod 4 q8List = cyclotomicThree (ZMod 4) * modFourNumPoly := by
    rw [← ofListMod_cyclotomicThree 4, ← ofListMod_q4, ← ofListMod_lmulMod]
    exact ofListMod_eq_of_lnorm rfl
  rw [hnum, show (3 : ℕ) = 1 + 2 by omega, pow_add, pow_one, Polynomial.coe_mul,
    Polynomial.coe_mul, mul_assoc] at hm
  have hu : PowerSeries.coeff 0 (cyclotomicThree (ZMod 4) : PowerSeries (ZMod 4)) = 1 := by
    rw [poly_coe_coeff_zero]
    simpa using coeff_zero_cyclotomicThree_pow (ZMod 4) 1
  exact eq_of_mul_left_coeff_zero_one hu hm

/-- Explicit modulo-`2` generating function: `A(x) = 1 + x` in `(ZMod 2)[[x]]`. -/
theorem ogfMod_two_eq :
    ogfMod 2 = ((1 + Polynomial.X : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
  have hd : 2 ∣ 4 := by norm_num
  have hm := congrArg (PowerSeries.map (ZMod.castHom hd (ZMod 2))) ogfMod_four_rational
  rw [map_mul, zmod_castHom_ogfMod hd, map_poly_coe_powerSeries, map_poly_coe_powerSeries,
    Polynomial.map_pow, zmod_castHom_cyclotomicThree hd, ← ofListMod_q4, map_ofListMod hd] at hm
  have h1x : ofListMod 2 [1, 1] = 1 + Polynomial.X := by simp [ofListMod]
  have hnum : ofListMod 2 q4List = cyclotomicThree (ZMod 2) ^ 2 * (1 + Polynomial.X) := by
    rw [← ofListMod_cyclotomicThree 2, ← ofListMod_lpowMod, ← h1x, ← ofListMod_lmulMod]
    exact ofListMod_eq_of_lnorm rfl
  rw [hnum, Polynomial.coe_mul] at hm
  have hu : PowerSeries.coeff 0
      ((cyclotomicThree (ZMod 2) ^ 2 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) = 1 := by
    rw [poly_coe_coeff_zero, coeff_zero_cyclotomicThree_pow]
  exact eq_of_mul_left_coeff_zero_one hu hm

/-! ### Exact minimal `(T, n0)` modulo `2, 4, 8, 16, 32`, Hanna's conjectures, and `2`-adic
valuations -/

/-- Parity of `a(n)`: `a(n)` is even for every `n >= 2` (while `a(0) = a(1) = 1`). -/
theorem seqA_even_of_two_le {n : ℕ} (hn : 2 ≤ n) : (2 : ℤ) ∣ seqA n := by
  have hc := congrArg (PowerSeries.coeff n) ogfMod_two_eq
  rw [coeff_ogfMod, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X, if_neg (by omega), if_neg (by omega), add_zero] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (seqA n) 2).mp hc

/-- Exact minimal period `1` and minimal preperiod `2` of `(a(n) mod 2)_{n >= 0}`. -/
theorem seqA_mod_two_minimal_period : IsMinimalPeriodMod 2 1 2 := by
  have hper : IsPeriodicModFrom 2 1 2 := fun n hn => by
    rw [int_modEq_iff_zmod_eq,
      (ZMod.intCast_zmod_eq_zero_iff_dvd (seqA (n + 1)) 2).mpr (seqA_even_of_two_le (by omega)),
      (ZMod.intCast_zmod_eq_zero_iff_dvd (seqA n) 2).mpr (seqA_even_of_two_le hn)]
  refine isMinimalPeriodMod_of_divisors (by omega) hper (fun _ h1 h2 => by omega) (Or.inr ?_)
  have h1 := congrArg (PowerSeries.coeff 1) ogfMod_two_eq
  have h2 := congrArg (PowerSeries.coeff 2) ogfMod_two_eq
  rw [coeff_ogfMod, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X] at h1 h2
  simp only [if_neg (by omega : (1 : ℕ) ≠ 0), zero_add,
    if_neg (by omega : (2 : ℕ) ≠ 0), if_neg (by omega : (1 : ℕ) ≠ 2)] at h1 h2
  change (seqA 2 : ZMod 2) ≠ (seqA 1 : ZMod 2)
  rw [h2, h1]
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1)

private def ini4List : List ℕ :=
  [1, 1, 2, 0]

private def per4List : List ℕ :=
  [2, 0, 0, 2, 2, 2]

private def ini8List : List ℕ :=
  [1, 1, 2, 4, 2, 4]

private def per8List : List ℕ :=
  [0, 2, 6, 2, 2, 0, 4, 6, 6, 6, 6, 0]

private def ini16List : List ℕ :=
  [1, 1, 2, 4, 10, 12, 8, 2]

private def per16List : List ℕ :=
  [6, 10, 2, 8, 12, 6, 14, 14, 6, 8, 0, 2, 6, 2, 10, 8, 4, 14, 14, 6, 14, 8, 8, 10]

private def ini32List : List ℕ :=
  [1, 1, 2, 4, 10, 28, 24, 18, 6, 26]

private def per32List : List ℕ :=
  [18, 8, 12, 22, 14, 30, 22, 24, 0, 18, 6, 2, 10, 8, 4, 30, 30, 22, 14, 24, 24, 26, 22,
    26, 2, 8, 28, 6, 14, 14, 6, 24, 16, 2, 6, 18, 26, 8, 20, 14, 30, 6, 30, 24, 8, 10,
    22, 10]

private lemma eval_mod_four :
    (∀ n < 4, (seqA n : ZMod 4) = ((ini4List.getD n 0 : ℕ) : ZMod 4)) ∧
      (∀ q r, r < 6 → (seqA (4 + 6 * q + r) : ZMod 4) = ((per4List.getD r 0 : ℕ) : ZMod 4)) ∧
      IsPeriodicModFrom 4 6 4 := by
  have hd : ofListMod 4 (lpowMod 4 [1, 1, 1] 2) = cyclotomicThree (ZMod 4) ^ 2 := by
    rw [ofListMod_lpowMod, ofListMod_cyclotomicThree]
  exact ogfMod_list_table (dL := lpowMod 4 [1, 1, 1] 2) (uL := q4List)
    (iniL := ini4List) (perL := per4List) (by omega) (by omega)
    (by rw [hd]; exact coeff_zero_cyclotomicThree_pow (ZMod 4) 2)
    (by rw [hd, ofListMod_q4]; exact ogfMod_four_rational) rfl (by simp [ini4List])
    (by simp [per4List])

private lemma eval_mod_eight :
    (∀ n < 6, (seqA n : ZMod 8) = ((ini8List.getD n 0 : ℕ) : ZMod 8)) ∧
      (∀ q r, r < 12 → (seqA (6 + 12 * q + r) : ZMod 8) = ((per8List.getD r 0 : ℕ) : ZMod 8)) ∧
      IsPeriodicModFrom 8 12 6 := by
  have hd : ofListMod 8 (lpowMod 8 [1, 1, 1] 3) = cyclotomicThree (ZMod 8) ^ 3 := by
    rw [ofListMod_lpowMod, ofListMod_cyclotomicThree]
  exact ogfMod_list_table (dL := lpowMod 8 [1, 1, 1] 3) (uL := q8List)
    (iniL := ini8List) (perL := per8List) (by omega) (by omega)
    (by rw [hd]; exact coeff_zero_cyclotomicThree_pow (ZMod 8) 3)
    (by rw [hd, ofListMod_q8]; exact ogfMod_eight_rational) rfl (by simp [ini8List])
    (by simp [per8List])

private lemma eval_mod_sixteen :
    (∀ n < 8, (seqA n : ZMod 16) = ((ini16List.getD n 0 : ℕ) : ZMod 16)) ∧
      (∀ q r, r < 24 →
        (seqA (8 + 24 * q + r) : ZMod 16) = ((per16List.getD r 0 : ℕ) : ZMod 16)) ∧
      IsPeriodicModFrom 16 24 8 := by
  have hd : ofListMod 16 (lpowMod 16 [1, 1, 1] 3) = cyclotomicThree (ZMod 16) ^ 3 := by
    rw [ofListMod_lpowMod, ofListMod_cyclotomicThree]
  exact ogfMod_list_table (dL := lpowMod 16 [1, 1, 1] 3) (uL := q16List)
    (iniL := ini16List) (perL := per16List) (by omega) (by omega)
    (by rw [hd]; exact coeff_zero_cyclotomicThree_pow (ZMod 16) 3)
    (by rw [hd, ofListMod_q16]; exact ogfMod_sixteen_rational) rfl (by simp [ini16List])
    (by simp [per16List])

private lemma eval_mod_thirtyTwo :
    (∀ n < 10, (seqA n : ZMod 32) = ((ini32List.getD n 0 : ℕ) : ZMod 32)) ∧
      (∀ q r, r < 48 →
        (seqA (10 + 48 * q + r) : ZMod 32) = ((per32List.getD r 0 : ℕ) : ZMod 32)) ∧
      IsPeriodicModFrom 32 48 10 := by
  have hd : ofListMod 32 (lpowMod 32 [1, 1, 1] 5) = cyclotomicThree (ZMod 32) ^ 5 := by
    rw [ofListMod_lpowMod, ofListMod_cyclotomicThree]
  exact ogfMod_list_table (dL := lpowMod 32 [1, 1, 1] 5) (uL := q32List)
    (iniL := ini32List) (perL := per32List) (by omega) (by omega)
    (by rw [hd]; exact coeff_zero_cyclotomicThree_pow (ZMod 32) 5)
    (by rw [hd, ofListMod_q32]; exact ogfMod_thirtyTwo_rational) rfl (by simp [ini32List])
    (by simp [per32List])

private lemma dvd_two_three_cov {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd2 : d < 2 ^ a * 3 ^ b) (hdd : d ∣ 2 ^ a * 3 ^ b) :
    d ∣ 2 ^ a * 3 ^ b / 2 ∨ d ∣ 2 ^ a * 3 ^ b / 3 := by
  rcases hdd with ⟨c, hc⟩
  have hpos : 0 < 2 ^ a * 3 ^ b := mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hc1 : c ≠ 1 := fun h => by rw [h, mul_one] at hc; omega
  rcases Nat.exists_prime_and_dvd hc1 with ⟨p, hp, e, rfl⟩
  have hpk : p ∣ 2 ^ a * 3 ^ b := ⟨d * e, by rw [hc]; ring⟩
  rcases hp.dvd_mul.mp hpk with h2 | h3
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    subst hp2
    have hsplit : 2 ^ a * 3 ^ b = 2 * (2 ^ (a - 1) * 3 ^ b) := by
      conv_lhs => rw [show a = a - 1 + 1 by omega, pow_succ']
      ring
    rw [hsplit, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [hsplit] at hc
    exact Or.inl ⟨e, by linarith⟩
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    subst hp3
    have hsplit : 2 ^ a * 3 ^ b = 3 * (2 ^ a * 3 ^ (b - 1)) := by
      conv_lhs => rw [show b = b - 1 + 1 by omega, pow_succ']
      ring
    rw [hsplit, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
    rw [hsplit] at hc
    exact Or.inr ⟨e, by linarith⟩

private lemma min_period_two_divs {m T n0 D1 D2 r0 : ℕ} [NeZero m] {iniL perL : List ℕ}
    (hT : 0 < T) (hn0 : 1 ≤ n0) (hr0 : n0 ≤ r0)
    (heval : (∀ n < n0, (seqA n : ZMod m) = ((iniL.getD n 0 : ℕ) : ZMod m)) ∧
      (∀ q r, r < T → (seqA (n0 + T * q + r) : ZMod m) = ((perL.getD r 0 : ℕ) : ZMod m)) ∧
      IsPeriodicModFrom m T n0)
    (hcov : ∀ d : ℕ, 0 < d → d < T → d ∣ T → d ∣ D1 ∨ d ∣ D2)
    (hw1 : perL.getD ((r0 + D1 - n0) % T) 0 ≠ perL.getD ((r0 - n0) % T) 0 ∧
      perL.getD ((r0 + D1 - n0) % T) 0 < m ∧ perL.getD ((r0 - n0) % T) 0 < m)
    (hw2 : perL.getD ((r0 + D2 - n0) % T) 0 ≠ perL.getD ((r0 - n0) % T) 0 ∧
      perL.getD ((r0 + D2 - n0) % T) 0 < m ∧ perL.getD ((r0 - n0) % T) 0 < m)
    (hpre : perL.getD (T - 1) 0 ≠ iniL.getD (n0 - 1) 0 ∧
      perL.getD (T - 1) 0 < m ∧ iniL.getD (n0 - 1) 0 < m) :
    IsMinimalPeriodMod m T n0 := by
  rcases heval with ⟨hlt, hqr, hper⟩
  have hat : ∀ k : ℕ, n0 ≤ k →
      (seqA k : ZMod m) = ((perL.getD ((k - n0) % T) 0 : ℕ) : ZMod m) := by
    intro k hk
    have hdiv := Nat.div_add_mod (k - n0) T
    have hkeq : k = n0 + T * ((k - n0) / T) + (k - n0) % T := by omega
    conv_lhs => rw [hkeq]
    exact hqr _ _ (Nat.mod_lt _ hT)
  apply isMinimalPeriodMod_of_divisors hT hper
  · intro d hd1 hd2 hdd
    rcases hcov d hd1 hd2 hdd with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine fun M hM => not_isPeriodicModFrom_of_witness hT hper hr0 ?_ M
        (hc ▸ isPeriodicModFrom_mul hM c)
      rw [hat (r0 + D1) (by omega), hat r0 hr0]
      exact zmod_val_ne hw1.2.1 hw1.2.2 hw1.1
    · refine fun M hM => not_isPeriodicModFrom_of_witness hT hper hr0 ?_ M
        (hc ▸ isPeriodicModFrom_mul hM c)
      rw [hat (r0 + D2) (by omega), hat r0 hr0]
      exact zmod_val_ne hw2.2.1 hw2.2.2 hw2.1
  · right
    rw [show n0 - 1 + T = n0 + T * 0 + (T - 1) by omega, hqr 0 (T - 1) (by omega),
      hlt (n0 - 1) (by omega)]
    exact zmod_val_ne hpre.2.1 hpre.2.2 hpre.1

/-- Exact minimal period `6` and minimal preperiod `4` of `(a(n) mod 4)_{n >= 0}`. -/
theorem seqA_mod_four_minimal_period : IsMinimalPeriodMod 4 6 4 :=
  min_period_two_divs (D1 := 3) (D2 := 2) (r0 := 5) (by omega) (by omega) (by omega)
    eval_mod_four (fun _ _ => dvd_two_three_cov (a := 1) (b := 1) (by omega) (by omega))
    (by simp [per4List]) (by simp [per4List]) (by simp [per4List, ini4List])

/-- Exact minimal period `12` and minimal preperiod `6` of `(a(n) mod 8)_{n >= 0}`. -/
theorem seqA_mod_eight_minimal_period : IsMinimalPeriodMod 8 12 6 :=
  min_period_two_divs (D1 := 6) (D2 := 4) (r0 := 6) (by omega) (by omega) (by omega)
    eval_mod_eight (fun _ _ => dvd_two_three_cov (a := 2) (b := 1) (by omega) (by omega))
    (by simp [per8List]) (by simp [per8List]) (by simp [per8List, ini8List])

/-- Exact minimal period `24` and minimal preperiod `8` of `(a(n) mod 16)_{n >= 0}`. -/
theorem seqA_mod_sixteen_minimal_period : IsMinimalPeriodMod 16 24 8 :=
  min_period_two_divs (D1 := 12) (D2 := 8) (r0 := 18) (by omega) (by omega) (by omega)
    eval_mod_sixteen (fun _ _ => dvd_two_three_cov (a := 3) (b := 1) (by omega) (by omega))
    (by simp [per16List]) (by simp [per16List]) (by simp [per16List, ini16List])

/-- Exact minimal period `48` and minimal preperiod `10` of `(a(n) mod 32)_{n >= 0}`. -/
theorem seqA_mod_thirtyTwo_minimal_period : IsMinimalPeriodMod 32 48 10 :=
  min_period_two_divs (D1 := 24) (D2 := 16) (r0 := 18) (by omega) (by omega) (by omega)
    eval_mod_thirtyTwo (fun _ _ => dvd_two_three_cov (a := 4) (b := 1) (by omega) (by omega))
    (by simp [per32List]) (by simp [per32List]) (by simp [per32List, ini32List])

/-- Paul D. Hanna's first conjecture on OEIS A363110: for every `n > 0` and every `k` in
`{0, 5}`, `a(6*n + k) == 0 (mod 4)`. -/
theorem hanna_conjecture_one (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ∈ ({0, 5} : Finset ℕ)) :
    seqA (6 * n + k) ≡ 0 [ZMOD 4] := by
  rcases eval_mod_four with ⟨_, hqr, _⟩
  change seqA (6 * n + k) ≡ 0 [ZMOD ((4 : ℕ) : ℤ)]
  rw [int_modEq_iff_zmod_eq, Int.cast_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [show 6 * n + 0 = 4 + 6 * (n - 1) + 2 by omega, hqr (n - 1) 2 (by omega)]
    rfl
  · rw [show 6 * n + 5 = 4 + 6 * n + 1 by omega, hqr n 1 (by omega)]
    rfl

/-- Paul D. Hanna's second conjecture on OEIS A363110: for every `n > 0` and every `k` in
`{1, 2, 3, 4}`, `a(6*n + k) == 2 (mod 4)`. -/
theorem hanna_conjecture_two (n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    seqA (6 * n + k) ≡ 2 [ZMOD 4] := by
  rcases eval_mod_four with ⟨_, hqr, _⟩
  change seqA (6 * n + k) ≡ 2 [ZMOD ((4 : ℕ) : ℤ)]
  rw [int_modEq_iff_zmod_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 6 * n + 1 = 4 + 6 * (n - 1) + 3 by omega, hqr (n - 1) 3 (by omega)]
    rfl
  · rw [show 6 * n + 2 = 4 + 6 * (n - 1) + 4 by omega, hqr (n - 1) 4 (by omega)]
    rfl
  · rw [show 6 * n + 3 = 4 + 6 * (n - 1) + 5 by omega, hqr (n - 1) 5 (by omega)]
    rfl
  · rw [show 6 * n + 4 = 4 + 6 * n + 0 by omega, hqr n 0 (by omega)]
    rfl

/-- Full resolution of both conjectures of Paul D. Hanna on OEIS A363110. -/
theorem hanna_conjectures :
    (∀ n : ℕ, 0 < n → ∀ k ∈ ({0, 5} : Finset ℕ), seqA (6 * n + k) ≡ 0 [ZMOD 4]) ∧
      (∀ n : ℕ, 0 < n → ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), seqA (6 * n + k) ≡ 2 [ZMOD 4]) :=
  ⟨hanna_conjecture_one, hanna_conjecture_two⟩

private lemma padicValInt_two_eq_of_modEq {x : ℤ} {v : ℕ}
    (h : x ≡ (2 : ℤ) ^ v [ZMOD (2 : ℤ) ^ (v + 1)]) :
    padicValInt 2 x = v := by
  have hf2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub : (2 : ℤ) ^ (v + 1) ∣ x - (2 : ℤ) ^ v := h.symm.dvd
  have hdvd : (2 : ℤ) ^ v ∣ x := by
    have h1 : (2 : ℤ) ^ v ∣ x - (2 : ℤ) ^ v := dvd_trans ⟨2, by rw [pow_succ]⟩ hsub
    simpa using dvd_add h1 (dvd_refl ((2 : ℤ) ^ v))
  have hndvd : ¬ (2 : ℤ) ^ (v + 1) ∣ x := by
    intro h2
    have h3 : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ v := by simpa using dvd_sub h2 hsub
    rcases h3 with ⟨c, hc⟩
    rw [pow_succ] at hc
    have hpos : (2 : ℤ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
    have h1 : (1 : ℤ) = 2 * c := mul_left_cancel₀ hpos (by linear_combination hc)
    omega
  have hx0 : x ≠ 0 := fun hx => hndvd (hx ▸ dvd_zero _)
  have hge : v ≤ padicValInt 2 x := ((padicValInt_dvd_iff v x).mp hdvd).resolve_left hx0
  have hlt : ¬ v + 1 ≤ padicValInt 2 x := fun hle =>
    hndvd ((padicValInt_dvd_iff (v + 1) x).mpr (Or.inr hle))
  omega

/-- Modulo-`16` supercongruence on `6*n + 5`: `a(6*n + 5) == 8 (mod 16)` for every `n > 0`. -/
theorem seqA_six_mul_add_five_mod_sixteen (n : ℕ) (hn : 0 < n) :
    seqA (6 * n + 5) ≡ 8 [ZMOD 16] := by
  rcases eval_mod_sixteen with ⟨_, hqr, _⟩
  change seqA (6 * n + 5) ≡ 8 [ZMOD ((16 : ℕ) : ℤ)]
  rw [int_modEq_iff_zmod_eq]
  set q := (n - 1) / 4
  set j := (n - 1) % 4
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hnq : n = 4 * q + j + 1 := by
    have := Nat.div_add_mod (n - 1) 4
    omega
  rcases hj with hj | hj | hj | hj
  · rw [show 6 * n + 5 = 8 + 24 * q + 3 by omega, hqr q 3 (by omega)]
    rfl
  · rw [show 6 * n + 5 = 8 + 24 * q + 9 by omega, hqr q 9 (by omega)]
    rfl
  · rw [show 6 * n + 5 = 8 + 24 * q + 15 by omega, hqr q 15 (by omega)]
    rfl
  · rw [show 6 * n + 5 = 8 + 24 * q + 21 by omega, hqr q 21 (by omega)]
    rfl

/-- Exact `2`-adic valuation `v_2(a(6*n + k)) = 1` for every `n > 0` and `k` in `{1, 2, 3, 4}`. -/
theorem padicValInt_two_seqA_one_to_four (n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    padicValInt 2 (seqA (6 * n + k)) = 1 :=
  padicValInt_two_eq_of_modEq (v := 1) (by simpa using hanna_conjecture_two n hn k hk)

/-- Exact `2`-adic valuation `v_2(a(6*n + 5)) = 3` for every `n > 0` (whereas `a(5) = 28` has
`v_2(a(5)) = 2`). -/
theorem padicValInt_two_seqA_five (n : ℕ) (hn : 0 < n) :
    padicValInt 2 (seqA (6 * n + 5)) = 3 :=
  padicValInt_two_eq_of_modEq (v := 3) (by simpa using seqA_six_mul_add_five_mod_sixteen n hn)

/-- Exact `2`-adic valuation `v_2(a(12*n)) = 2` for every `n > 0`. -/
theorem padicValInt_two_seqA_twelve_mul (n : ℕ) (hn : 0 < n) :
    padicValInt 2 (seqA (12 * n)) = 2 := by
  apply padicValInt_two_eq_of_modEq (v := 2)
  rcases eval_mod_eight with ⟨_, hqr, _⟩
  change seqA (12 * n) ≡ 4 [ZMOD ((8 : ℕ) : ℤ)]
  rw [int_modEq_iff_zmod_eq, show 12 * n = 6 + 12 * (n - 1) + 6 by omega,
    hqr (n - 1) 6 (by omega)]
  rfl

/-- Exact `2`-adic valuation `v_2(a(24*n + 6)) = 3` for every `n >= 0`. -/
theorem padicValInt_two_seqA_twentyFour_add_six (n : ℕ) :
    padicValInt 2 (seqA (24 * n + 6)) = 3 := by
  apply padicValInt_two_eq_of_modEq (v := 3)
  rcases eval_mod_sixteen with ⟨hlt, hqr, _⟩
  change seqA (24 * n + 6) ≡ 8 [ZMOD ((16 : ℕ) : ℤ)]
  rw [int_modEq_iff_zmod_eq]
  cases n with
  | zero =>
    rw [show 24 * 0 + 6 = 6 by omega, hlt 6 (by omega)]
    rfl
  | succ m =>
    rw [show 24 * (m + 1) + 6 = 8 + 24 * m + 22 by omega, hqr m 22 (by omega)]
    rfl

/-- Exact `2`-adic valuation `v_2(a(48*n + 42)) = 4` for every `n >= 0`. -/
theorem padicValInt_two_seqA_fortyEight_add_fortyTwo (n : ℕ) :
    padicValInt 2 (seqA (48 * n + 42)) = 4 := by
  apply padicValInt_two_eq_of_modEq (v := 4)
  rcases eval_mod_thirtyTwo with ⟨_, hqr, _⟩
  change seqA (48 * n + 42) ≡ 16 [ZMOD ((32 : ℕ) : ℤ)]
  rw [int_modEq_iff_zmod_eq, show 48 * n + 42 = 10 + 48 * n + 32 by omega,
    hqr n 32 (by omega)]
  rfl

/-- Divisibility `32 | a(48*n + 18)` for every `n >= 0`. -/
theorem thirtyTwo_dvd_seqA_fortyEight_add_eighteen (n : ℕ) :
    (32 : ℤ) ∣ seqA (48 * n + 18) := by
  rcases eval_mod_thirtyTwo with ⟨_, hqr, _⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp
  rw [show 48 * n + 18 = 10 + 48 * n + 8 by omega, hqr n 8 (by omega)]
  rfl

/-! ### Explicit rational generating functions, exact minimal periods, and zero counts modulo
`9`, `3`, and `5` -/

private def q9List : List ℕ :=
  [1, 1, 0, 0, 3, 8, 0, 1, 6]

private def per9List : List ℕ :=
  [1, 2, 4, 1, 1, 7, 0, 6, 5, 4, 8, 0, 2, 3, 4, 2, 6, 0, 0, 2, 0, 2, 5, 1, 4, 8, 7, 7, 4,
    4, 3, 3, 8, 1, 2, 6, 5, 0, 7, 8, 0, 6, 3, 8, 3, 8, 8, 7, 7, 5, 1, 4, 7, 1, 6, 0, 2,
    7, 5, 3, 8, 6, 1, 5, 3, 3, 6, 5, 6, 5, 2, 4]

private def per3List : List ℕ :=
  [1, 1, 2, 1, 1, 1, 1, 0, 0, 2, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 2, 0, 2, 2]

private def u5List : List ℕ :=
  [1, 1, 2, 4, 4, 1, 4, 3]

private def per5List : List ℕ :=
  [1, 1, 2, 4, 0, 3, 3, 1, 3, 0, 2, 1, 0, 0, 4, 2, 1, 3, 2, 2, 2, 0, 2, 0, 0, 4, 3, 1, 4,
    1, 4, 3, 2, 3, 3, 3, 4, 3, 0, 4, 0, 1, 3, 4, 1, 3, 3, 2, 4, 2, 4, 3, 3, 4, 0, 0, 1,
    1, 4, 0, 3, 1, 1, 1, 4, 4, 4, 1, 0, 1, 4, 4, 3, 0, 0, 0, 2, 2, 1, 2, 0, 4, 0, 2, 2,
    4, 2, 3, 3, 2, 0, 3, 4, 4, 0, 1, 2, 3, 1, 2, 1, 0, 2, 4, 4, 2, 1, 4, 1, 2, 3, 0, 2,
    0, 1, 0, 3, 2, 1, 3]

private lemma ofListMod_q9 : ofListMod 9 q9List = modNineNumPoly := by
  simp only [q9List, ofListMod, modNineNumPoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    map_ofNat, map_one, map_zero, mul_zero, add_zero]
  ring

private lemma ofListMod_den3_9 : ofListMod 9 [1, 0, 8, 8, 8] = primeDenLiftPoly 3 9 := by
  have hicc : Finset.Icc (3 - 1) (2 * 3 - 2) = {2, 3, 4} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h8 : (8 : ZMod 9) = -1 := by
    have h9 : (9 : ZMod 9) = 0 := ZMod.natCast_self 9
    linear_combination h9
  unfold primeDenLiftPoly
  rw [hicc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [ofListMod, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, h8, map_one, map_zero,
    map_neg, mul_zero, add_zero]
  ring

/-- Explicit modulo-`9` rationality: `(1 - x^2 - x^3 - x^4)^2 * A(x) = modNineNumPoly` in
`(ZMod 9)[[x]]`, where `modNineNumPoly = 1 + x + 3*x^4 + 8*x^5 + x^7 + 6*x^8`. -/
theorem ogfMod_nine_rational :
    ((primeDenLiftPoly 3 9 ^ 2 : Polynomial (ZMod 9)) : PowerSeries (ZMod 9)) * ogfMod 9 =
      (modNineNumPoly : PowerSeries (ZMod 9)) := by
  have hper : ∀ a : ℕ, blockDenPoly 9 (a + 3) = blockDenPoly 9 a :=
    blockDenPoly_prime_pow_periodic Nat.prime_three (r := 2) (by omega)
  let qL : ℕ → List ℕ
    | 0 => [1, 0, 7, 4, 7, 1, 1, 1, 0, 1, 3, 3]
    | 1 => [0, 1, 0, 6, 5, 5, 2, 1, 8, 8, 3, 6]
    | _ => [0, 0, 2, 8, 0, 2, 6, 8, 7, 0, 3]
  have hsum_j : ∀ j < 3,
      (blockDenPoly 9 j : PowerSeries (ZMod 9)) *
          (blockSeries 9 j + blockSeries 9 (j + 3) + blockSeries 9 (j + 6)) =
        ((blockNumPoly 9 j + blockNumPoly 9 (j + 3) + blockNumPoly 9 (j + 6) :
          Polynomial (ZMod 9)) : PowerSeries (ZMod 9)) := by
    intro j hj
    have hb0 := blockDenPoly_mul_blockSeries (m := 9) (a := j) (by omega) (by omega)
    have hb1 := blockDenPoly_mul_blockSeries (m := 9) (a := j + 3) (by omega) (by omega)
    have hb2 := blockDenPoly_mul_blockSeries (m := 9) (a := j + 6) (by omega) (by omega)
    rw [hper j] at hb1
    rw [show j + 6 = j + 3 + 3 by omega, hper (j + 3), hper j] at hb2
    rw [mul_add, mul_add, hb0, hb1, hb2, Polynomial.coe_add, Polynomial.coe_add]
  have hid : ∀ j < 3,
      primeDenLiftPoly 3 9 ^ 2 *
          (blockNumPoly 9 j + blockNumPoly 9 (j + 3) + blockNumPoly 9 (j + 6)) =
        ofListMod 9 (qL j) * blockDenPoly 9 j := by
    intro j hj
    rw [← ofListMod_den3_9, ← ofListMod_lpowMod,
      ← ofListMod_lblockNum 9 j (by omega) (by omega),
      ← ofListMod_lblockNum 9 (j + 3) (by omega) (by omega),
      ← ofListMod_lblockNum 9 (j + 6) (by omega) (by omega),
      ← ofListMod_lblockDen 9 j (by omega), ← ofListMod_laddMod, ← ofListMod_laddMod,
      ← ofListMod_lmulMod, ← ofListMod_lmulMod]
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjc with rfl | rfl | rfl <;> exact ofListMod_eq_of_leq2 rfl rfl rfl rfl
  set D2 : PowerSeries (ZMod 9) :=
    ((primeDenLiftPoly 3 9 ^ 2 : Polynomial (ZMod 9)) : PowerSeries (ZMod 9))
  have hcancel : ∀ j < 3,
      D2 * (blockSeries 9 j + blockSeries 9 (j + 3) + blockSeries 9 (j + 6)) =
        (ofListMod 9 (qL j) : PowerSeries (ZMod 9)) := by
    intro j hj
    have hu : PowerSeries.coeff 0 (blockDenPoly 9 j : PowerSeries (ZMod 9)) = 1 := by
      rw [poly_coe_coeff_zero, coeff_blockDenPoly_zero (by omega) j]
    apply eq_of_mul_left_coeff_zero_one hu
    calc
      (blockDenPoly 9 j : PowerSeries (ZMod 9)) *
          (D2 * (blockSeries 9 j + blockSeries 9 (j + 3) + blockSeries 9 (j + 6)))
          = D2 * ((blockDenPoly 9 j : PowerSeries (ZMod 9)) *
              (blockSeries 9 j + blockSeries 9 (j + 3) + blockSeries 9 (j + 6))) := by ring
      _ = ((primeDenLiftPoly 3 9 ^ 2 *
              (blockNumPoly 9 j + blockNumPoly 9 (j + 3) + blockNumPoly 9 (j + 6)) :
            Polynomial (ZMod 9)) : PowerSeries (ZMod 9)) := by
            rw [hsum_j j hj, Polynomial.coe_mul]
      _ = ((ofListMod 9 (qL j) * blockDenPoly 9 j : Polynomial (ZMod 9)) :
            PowerSeries (ZMod 9)) := by rw [hid j hj]
      _ = (blockDenPoly 9 j : PowerSeries (ZMod 9)) *
            (ofListMod 9 (qL j) : PowerSeries (ZMod 9)) := by rw [Polynomial.coe_mul, mul_comm]
  have hogf : ogfMod 9 =
      (blockSeries 9 0 + blockSeries 9 3 + blockSeries 9 6) +
        (blockSeries 9 1 + blockSeries 9 4 + blockSeries 9 7) +
        (blockSeries 9 2 + blockSeries 9 5 + blockSeries 9 8) := by
    rw [ogfMod_eq_sum_blockSeries (by omega : 1 ≤ 9)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  rw [hogf, mul_add, mul_add, hcancel 0 (by omega), hcancel 1 (by omega), hcancel 2 (by omega),
    ← Polynomial.coe_add, ← Polynomial.coe_add]
  congr 1
  rw [← ofListMod_laddMod, ← ofListMod_laddMod, ← ofListMod_q9]
  exact ofListMod_eq_of_lnorm rfl

private lemma eval_mod_nine :
    (∀ n < 1, (seqA n : ZMod 9) = (([1].getD n 0 : ℕ) : ZMod 9)) ∧
      (∀ q r, r < 72 → (seqA (1 + 72 * q + r) : ZMod 9) = ((per9List.getD r 0 : ℕ) : ZMod 9)) ∧
      IsPeriodicModFrom 9 72 1 := by
  have hd : ofListMod 9 (lpowMod 9 [1, 0, 8, 8, 8] 2) = primeDenLiftPoly 3 9 ^ 2 := by
    rw [ofListMod_lpowMod, ofListMod_den3_9]
  exact ogfMod_list_table (dL := lpowMod 9 [1, 0, 8, 8, 8] 2) (uL := q9List)
    (iniL := [1]) (perL := per9List) (by omega) (by omega)
    (by rw [coeff_ofListMod]; rfl)
    (by rw [hd, ofListMod_q9]; exact ogfMod_nine_rational) rfl (by simp) (by simp [per9List])

/-- Exact minimal period `72` and minimal preperiod `1` of `(a(n) mod 9)_{n >= 0}`. -/
theorem seqA_mod_nine_minimal_period : IsMinimalPeriodMod 9 72 1 :=
  min_period_two_divs (D1 := 36) (D2 := 24) (r0 := 1) (by omega) (by omega) (by omega)
    eval_mod_nine (fun _ _ => dvd_two_three_cov (a := 3) (b := 2) (by omega) (by omega))
    (by simp [per9List]) (by simp [per9List]) (by simp [per9List])

private lemma ofListMod_den3_3 :
    ofListMod 3 [1, 0, 2, 2, 2] =
      (1 - Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4 : Polynomial (ZMod 3)) := by
  have h2 : (2 : ZMod 3) = -1 := by
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    linear_combination h3
  simp only [ofListMod, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, h2, map_one, map_zero,
    map_neg, mul_zero, add_zero]
  ring

private lemma ofListMod_u3 :
    ofListMod 3 [1, 1, 1, 2] =
      (1 + Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 : Polynomial (ZMod 3)) := by
  simp only [ofListMod, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, mul_zero, add_zero]
  ring

/-- Explicit modulo-`3` rationality:
`(1 - x^2 - x^3 - x^4) * A(x) = 1 + x + x^2 + 2*x^3` in `(ZMod 3)[[x]]`. -/
theorem ogfMod_three_rational :
    ((1 - Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4 : Polynomial (ZMod 3)) :
        PowerSeries (ZMod 3)) * ogfMod 3 =
      ((1 + Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 : Polynomial (ZMod 3)) :
        PowerSeries (ZMod 3)) := by
  have hd : 3 ∣ 9 := by norm_num
  have hm := congrArg (PowerSeries.map (ZMod.castHom hd (ZMod 3))) ogfMod_nine_rational
  rw [map_mul, zmod_castHom_ogfMod hd, map_poly_coe_powerSeries, map_poly_coe_powerSeries,
    Polynomial.map_pow, ← ofListMod_den3_9, ← ofListMod_q9, map_ofListMod hd,
    map_ofListMod hd] at hm
  have hD : ofListMod 3 [1, 0, 8, 8, 8] = ofListMod 3 [1, 0, 2, 2, 2] :=
    ofListMod_eq_of_lnorm rfl
  have hU : ofListMod 3 q9List = ofListMod 3 [1, 0, 2, 2, 2] * ofListMod 3 [1, 1, 1, 2] := by
    rw [← ofListMod_lmulMod]
    exact ofListMod_eq_of_lnorm rfl
  rw [hD, sq, hU, Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc] at hm
  have hu : PowerSeries.coeff 0 (ofListMod 3 [1, 0, 2, 2, 2] : PowerSeries (ZMod 3)) = 1 := by
    rw [poly_coe_coeff_zero, coeff_ofListMod]
    rfl
  rw [← ofListMod_den3_3, ← ofListMod_u3]
  exact eq_of_mul_left_coeff_zero_one hu hm

private lemma eval_mod_three :
    (∀ q r, r < 24 → (seqA (24 * q + r) : ZMod 3) = ((per3List.getD r 0 : ℕ) : ZMod 3)) ∧
      IsPeriodicModFrom 3 24 0 := by
  rcases ogfMod_list_table (m := 3) (T := 24) (n0 := 0) (dL := [1, 0, 2, 2, 2])
      (uL := [1, 1, 1, 2]) (iniL := []) (perL := per3List) (by omega) (by omega)
      (by rw [coeff_ofListMod]; rfl)
      (by rw [ofListMod_den3_3, ofListMod_u3]; exact ogfMod_three_rational)
      rfl (by simp) (by simp [per3List]) with ⟨_, hqr, hper⟩
  exact ⟨fun q r hr => by simpa using hqr q r hr, hper⟩

/-- Exact minimal pure period `24` (with preperiod `0`) of `(a(n) mod 3)_{n >= 0}`. -/
theorem seqA_mod_three_minimal_period : IsMinimalPeriodMod 3 24 0 := by
  rcases eval_mod_three with ⟨hqr, hper⟩
  refine isMinimalPeriodMod_of_divisors (by omega) hper ?_ (Or.inl rfl)
  intro d _ hd2 hdd
  have h0 : (seqA 0 : ZMod 3) = (1 : ℕ) := by simpa [per3List] using hqr 0 0 (by omega)
  have hcov : d ∣ 12 ∨ d ∣ 8 :=
    dvd_two_three_cov (a := 3) (b := 1) (by omega) (by omega) hd2 hdd
  rcases hcov with ⟨e, he⟩ | ⟨e, he⟩
  · refine fun M hM => not_isPeriodicModFrom_of_witness (by omega) hper (r := 0) (by omega) ?_ M
      (he ▸ isPeriodicModFrom_mul hM e)
    have h12 : (seqA (0 + 12) : ZMod 3) = (0 : ℕ) := by simpa [per3List] using hqr 0 12 (by omega)
    rw [h12, h0]
    exact zmod_val_ne (by omega) (by omega) (by omega)
  · refine fun M hM => not_isPeriodicModFrom_of_witness (by omega) hper (r := 0) (by omega) ?_ M
      (he ▸ isPeriodicModFrom_mul hM e)
    have h8 : (seqA (0 + 8) : ZMod 3) = (0 : ℕ) := by simpa [per3List] using hqr 0 8 (by omega)
    rw [h8, h0]
    exact zmod_val_ne (by omega) (by omega) (by omega)

/-- Exact zero count `8` (density `1 / 3`) of `a(n) mod 3` in a fundamental period of length
`24`. -/
theorem seqA_mod_three_zero_count :
    ((Finset.range 24).filter fun n => seqA n ≡ 0 [ZMOD 3]).card = 8 := by
  rcases eval_mod_three with ⟨hqr, _⟩
  have hc := lcountZeros_eq_card (m := 3) 24 per3List (fun n hn => by simpa using hqr 0 n hn)
  have h8 : lcountZeros 3 24 per3List = 8 := rfl
  exact hc.trans h8

/-- Explicit `3`-adic periodicity for all powers `3^r` (`r >= 1`): `(a(n) mod 3^r)_{n >= 0}` is
ultimately periodic with period `24 * 3^(3*r - 2)`. -/
theorem seqA_mod_three_pow_periodic {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, IsPeriodicModFrom (3 ^ r) (24 * 3 ^ (3 * r - 2)) N := by
  apply seqA_mod_prime_pow_explicit_period Nat.prime_three hr (by omega)
  have hden : primeDenPoly 3 = ofListMod 3 [1, 0, 2, 2, 2] := by
    rw [ofListMod_den3_3]
    have hicc : Finset.Icc (3 - 1) (2 * 3 - 2) = {2, 3, 4} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    unfold primeDenPoly
    rw [hicc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hx24 : (Polynomial.X ^ 24 - 1 : Polynomial (ZMod 3)) =
      ofListMod 3 (lsubMod 3 (lshift 24 [1]) [1]) := by
    simp [ofListMod_lsubMod 3 (by omega), ofListMod_lshift, ofListMod]
  rw [hden, hx24]
  refine ⟨ofListMod 3
    [2, 0, 2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 2, 1, 2, 0, 2, 0, 1, 2], ?_⟩
  rw [← ofListMod_lmulMod]
  exact ofListMod_eq_of_lnorm rfl

private lemma ofListMod_den5 : ofListMod 5 [1, 0, 0, 0, 4, 4, 4, 4, 4] = primeDenPoly 5 := by
  have hicc : Finset.Icc (5 - 1) (2 * 5 - 2) = {4, 5, 6, 7, 8} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h4 : (4 : ZMod 5) = -1 := by
    have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    linear_combination h5
  unfold primeDenPoly
  rw [hicc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [ofListMod, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, h4, map_one, map_zero,
    map_neg, mul_zero, add_zero]
  ring

private lemma ofListMod_u5 :
    ofListMod 5 u5List =
      (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 7 : Polynomial (ZMod 5)) := by
  simp only [u5List, ofListMod, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, mul_zero,
    add_zero]
  ring

/-- Explicit modulo-`5` rationality: `(1 - x^4 - x^5 - x^6 - x^7 - x^8) * A(x)` equals
`1 + x + 2*x^2 + 4*x^3 + 4*x^4 + x^5 + 4*x^6 + 3*x^7` in `(ZMod 5)[[x]]`. -/
theorem ogfMod_five_rational :
    (primeDenPoly 5 : PowerSeries (ZMod 5)) * ogfMod 5 =
      ((1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 +
          Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 7 : Polynomial (ZMod 5)) :
        PowerSeries (ZMod 5)) := by
  have hnum : primeNumPoly 5 = ofListMod 5 u5List := by
    unfold primeNumPoly
    have hsum : (Finset.range 5).sum (blockNumPoly 5) =
        ofListMod 5 (lsumRange 5 (lblockNum 5) 5) := by
      rw [ofListMod_lsumRange]
      exact Finset.sum_congr rfl (fun a ha =>
        (ofListMod_lblockNum 5 a (by omega) (le_of_lt (Finset.mem_range.mp ha))).symm)
    rw [hsum]
    exact ofListMod_eq_of_lnorm rfl
  have hp5 : Nat.Prime 5 := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hm5 hd => ?_⟩
    have hc : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hc with rfl | rfl | rfl <;> omega
  rw [← ofListMod_u5, ← hnum]
  exact ogfMod_prime_rational hp5

private lemma prime_five : Nat.Prime 5 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hm5 hd => ?_⟩
  have hc : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hc with rfl | rfl | rfl <;> omega

private lemma eval_mod_five :
    (∀ q r, r < 120 → (seqA (120 * q + r) : ZMod 5) = ((per5List.getD r 0 : ℕ) : ZMod 5)) ∧
      IsPeriodicModFrom 5 120 0 := by
  have hpoly : (1 - Polynomial.X ^ 120) * ofListMod 5 u5List =
      ofListMod 5 [1, 0, 0, 0, 4, 4, 4, 4, 4] *
        ((1 - Polynomial.X ^ 120) * ofListMod 5 [] + Polynomial.X ^ 0 * ofListMod 5 per5List) := by
    have hid : ofListMod 5 (lmulMod 5 (loneSub 5 120) u5List) =
        ofListMod 5 (lmulMod 5 [1, 0, 0, 0, 4, 4, 4, 4, 4] per5List) :=
      ofListMod_eq_of_leq4 rfl rfl rfl rfl rfl rfl
    simpa [ofListMod_lmulMod, ofListMod_loneSub 5 120 (by omega), ofListMod] using hid
  rcases ogfMod_list_table_poly (m := 5) (T := 120) (n0 := 0) (dL := [1, 0, 0, 0, 4, 4, 4, 4, 4])
      (uL := u5List) (iniL := []) (perL := per5List) (by omega)
      (by rw [coeff_ofListMod]; rfl)
      (by rw [ofListMod_den5, ofListMod_u5]; exact ogfMod_five_rational)
      hpoly (by simp) (by simp [per5List]) with ⟨_, hqr, hper⟩
  exact ⟨fun q r hr => by simpa using hqr q r hr, hper⟩

/-- Exact minimal pure period `120` (with preperiod `0`) of `(a(n) mod 5)_{n >= 0}`. -/
theorem seqA_mod_five_minimal_period : IsMinimalPeriodMod 5 120 0 := by
  rcases eval_mod_five with ⟨hqr, hper⟩
  refine isMinimalPeriodMod_of_divisors (by omega) hper ?_ (Or.inl rfl)
  intro d _ hd2 ⟨c, hc⟩
  have h0 : (seqA 0 : ZMod 5) = (1 : ℕ) := by simpa [per5List] using hqr 0 0 (by omega)
  have hcov : d ∣ 60 ∨ d ∣ 40 ∨ d ∣ 24 := by
    have hc1 : c ≠ 1 := fun h => by rw [h, mul_one] at hc; omega
    rcases Nat.exists_prime_and_dvd hc1 with ⟨p, hp, e, rfl⟩
    have h120 : p ∣ 2 ^ 3 * (3 * 5) := ⟨d * e, by linarith⟩
    rcases hp.dvd_mul.mp h120 with h2 | h35
    · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst hp2
      exact Or.inl ⟨e, by linarith⟩
    · rcases hp.dvd_mul.mp h35 with h3 | h5
      · have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        subst hp3
        exact Or.inr (Or.inl ⟨e, by linarith⟩)
      · have hp5 := (Nat.prime_dvd_prime_iff_eq hp prime_five).mp h5
        subst hp5
        exact Or.inr (Or.inr ⟨e, by linarith⟩)
  rcases hcov with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · refine fun M hM => not_isPeriodicModFrom_of_witness (by omega) hper (r := 0) (by omega) ?_ M
      (he ▸ isPeriodicModFrom_mul hM e)
    have h60 : (seqA (0 + 60) : ZMod 5) = (3 : ℕ) := by
      simpa [per5List] using hqr 0 60 (by omega)
    rw [h60, h0]
    exact zmod_val_ne (by omega) (by omega) (by omega)
  · refine fun M hM => not_isPeriodicModFrom_of_witness (by omega) hper (r := 0) (by omega) ?_ M
      (he ▸ isPeriodicModFrom_mul hM e)
    have h40 : (seqA (0 + 40) : ZMod 5) = (0 : ℕ) := by
      simpa [per5List] using hqr 0 40 (by omega)
    rw [h40, h0]
    exact zmod_val_ne (by omega) (by omega) (by omega)
  · refine fun M hM => not_isPeriodicModFrom_of_witness (by omega) hper (r := 0) (by omega) ?_ M
      (he ▸ isPeriodicModFrom_mul hM e)
    have h24 : (seqA (0 + 24) : ZMod 5) = (0 : ℕ) := by
      simpa [per5List] using hqr 0 24 (by omega)
    rw [h24, h0]
    exact zmod_val_ne (by omega) (by omega) (by omega)

/-- Exact zero count `24` (density `1 / 5`) of `a(n) mod 5` in a fundamental period of length
`120`. -/
theorem seqA_mod_five_zero_count :
    ((Finset.range 120).filter fun n => seqA n ≡ 0 [ZMOD 5]).card = 24 := by
  rcases eval_mod_five with ⟨hqr, _⟩
  have hc := lcountZeros_eq_card (m := 5) 120 per5List (fun n hn => by simpa using hqr 0 n hn)
  have h24 : lcountZeros 5 120 per5List = 24 := by
    rw [show (120 : ℕ) = 30 + (30 + (30 + 30)) from rfl, lcountZeros_add, lcountZeros_add,
      lcountZeros_add]
    have h1 : lcountZeros 5 30 per5List = 7 := rfl
    have h2 : lcountZeros 5 30 (ldrop 30 per5List) = 5 := rfl
    have h3 : lcountZeros 5 30 (ldrop 30 (ldrop 30 per5List)) = 6 := rfl
    have h4 : lcountZeros 5 30 (ldrop 30 (ldrop 30 (ldrop 30 per5List))) = 6 := rfl
    rw [h1, h2, h3, h4]
  exact hc.trans h24

/-- Explicit `5`-adic periodicity for all powers `5^r` (`r >= 1`): `(a(n) mod 5^r)_{n >= 0}` is
ultimately periodic with period `120 * 5^(3*r - 2)`. -/
theorem seqA_mod_five_pow_periodic {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, IsPeriodicModFrom (5 ^ r) (120 * 5 ^ (3 * r - 2)) N := by
  apply seqA_mod_prime_pow_explicit_period prime_five hr (by omega)
  rw [← ofListMod_den5]
  have hd1 : ofListMod 5 [1, 0, 0, 0, 4, 4, 4, 4, 4] ∣
      (Polynomial.X ^ 24 - 1 : Polynomial (ZMod 5)) ^ 2 := by
    have hx : (Polynomial.X ^ 24 - 1 : Polynomial (ZMod 5)) =
        ofListMod 5 (lsubMod 5 (lshift 24 [1]) [1]) := by
      simp [ofListMod_lsubMod 5 (by omega), ofListMod_lshift, ofListMod]
    rw [hx, ← ofListMod_lpowMod]
    refine ⟨ofListMod 5
      [1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 4, 1, 2, 4, 2, 2, 2, 4, 3, 1, 2, 4, 3, 0, 2, 4,
        3, 0, 1, 3, 2, 4, 0, 1, 4, 0, 0, 0, 1, 4], ?_⟩
    rw [← ofListMod_lmulMod]
    exact ofListMod_eq_of_lnorm rfl
  have hd2 : (Polynomial.X ^ 24 - 1 : Polynomial (ZMod 5)) ^ 2 ∣ (Polynomial.X ^ 120 - 1) := by
    refine ⟨(Polynomial.X ^ 24 - 1) ^ 3, ?_⟩
    set Y : Polynomial (ZMod 5) := Polynomial.X ^ 24
    have h5z : (5 : Polynomial (ZMod 5)) = 0 := by
      rw [← map_ofNat Polynomial.C 5, show (5 : ZMod 5) = 0 from ZMod.natCast_self 5, map_zero]
    have hid : Y ^ 5 - 1 - (Y - 1) ^ 2 * (Y - 1) ^ 3 =
        5 * (Y ^ 4 - 2 * Y ^ 3 + 2 * Y ^ 2 - Y) := by ring
    have hY5 : Y ^ 5 = Polynomial.X ^ 120 := by
      dsimp only [Y]
      rw [← pow_mul]
    rw [← hY5]
    rw [h5z, zero_mul] at hid
    exact sub_eq_zero.mp hid
  exact dvd_trans hd1 hd2

/-! ### Unconditional nonvanishing on `239 / 240` of all natural numbers and initial terms -/

/-- Modulo-`32` unconditional nonvanishing (`47 / 48` of all natural numbers): for every `n` with
`n mod 48 != 18`, `a(n) != 0`. -/
theorem seqA_ne_zero_of_mod_fortyEight {n : ℕ} (hmod : n % 48 ≠ 18) : seqA n ≠ 0 := by
  intro hz
  have h0 : (seqA n : ZMod 32) = 0 := by simp [hz]
  rcases eval_mod_thirtyTwo with ⟨hlt, hqr, _⟩
  by_cases hn10 : n < 10
  · rw [hlt n hn10] at h0
    exact lallPosModExcept_spec (m := 32) (skip := 10) ini32List 10 rfl n hn10 (by omega) h0
  · set q := (n - 10) / 48
    set r := (n - 10) % 48
    have hn_eq : n = 10 + 48 * q + r := by
      have := Nat.div_add_mod (n - 10) 48
      omega
    have hr : r < 48 := Nat.mod_lt _ (by omega)
    rw [hn_eq, hqr q r hr] at h0
    exact lallPosModExcept_spec (m := 32) (skip := 8) per32List 48 rfl r hr (by omega) h0

/-- Combined modulo-`32` and modulo-`5` unconditional nonvanishing (`239 / 240` of all natural
numbers): for every `n` with `n mod 240 != 210`, `a(n) != 0`. -/
theorem seqA_ne_zero_of_mod_twoForty {n : ℕ} (hmod : n % 240 ≠ 210) : seqA n ≠ 0 := by
  by_cases h48 : n % 48 = 18
  · intro hz
    have h0 : (seqA n : ZMod 5) = 0 := by simp [hz]
    rcases eval_mod_five with ⟨hqr, _⟩
    set q := n / 120
    set r := n % 120
    have hn_eq : n = 120 * q + r := (Nat.div_add_mod n 120).symm
    have hrc : r = 18 ∨ r = 42 ∨ r = 66 ∨ r = 114 := by omega
    rw [hn_eq, hqr q r (Nat.mod_lt _ (by omega))] at h0
    rcases hrc with hr | hr | hr | hr
    · rw [hr] at h0
      exact zmod_val_ne (m := 5) (a := 2) (b := 0) (by omega) (by omega) (by omega) h0
    · rw [hr] at h0
      exact zmod_val_ne (m := 5) (a := 3) (b := 0) (by omega) (by omega) (by omega) h0
    · rw [hr] at h0
      exact zmod_val_ne (m := 5) (a := 4) (b := 0) (by omega) (by omega) (by omega) h0
    · rw [hr] at h0
      exact zmod_val_ne (m := 5) (a := 1) (b := 0) (by omega) (by omega) (by omega) h0
  · exact seqA_ne_zero_of_mod_fortyEight h48

private noncomputable def ofListInt : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * ofListInt cs

private lemma coeff_ofListInt :
    ∀ (as : List ℤ) (k : ℕ), (ofListInt as).coeff k = as.getD k 0
  | [], _ => by simp [ofListInt]
  | _ :: _, 0 => by simp [ofListInt]
  | _ :: cs, k + 1 => by
    rw [ofListInt, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, coeff_ofListInt cs k]
    rfl

private def izAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: izAdd as bs

private lemma ofListInt_izAdd :
    ∀ as bs : List ℤ, ofListInt (izAdd as bs) = ofListInt as + ofListInt bs
  | [], _ => by simp [izAdd, ofListInt]
  | _ :: _, [] => by simp [izAdd, ofListInt]
  | _ :: as, _ :: bs => by
    simp only [izAdd, ofListInt, map_add, ofListInt_izAdd as bs]
    ring

private def izMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => izAdd (bs.map fun b => a * b) (0 :: izMul as bs)

private lemma ofListInt_map_mul (a : ℤ) :
    ∀ bs : List ℤ, ofListInt (bs.map fun b => a * b) = Polynomial.C a * ofListInt bs
  | [] => by simp [ofListInt]
  | _ :: bs => by
    simp only [List.map_cons, ofListInt, map_mul, ofListInt_map_mul a bs]
    ring

private lemma ofListInt_izMul :
    ∀ as bs : List ℤ, ofListInt (izMul as bs) = ofListInt as * ofListInt bs
  | [], _ => by simp [izMul, ofListInt]
  | _ :: as, bs => by
    simp only [izMul, ofListInt_izAdd, ofListInt_map_mul, ofListInt, map_zero, zero_add,
      ofListInt_izMul as bs]
    ring

private def izShift : ℕ → List ℤ → List ℤ
  | 0, as => as
  | k + 1, as => 0 :: izShift k as

private lemma ofListInt_izShift :
    ∀ (k : ℕ) (as : List ℤ), ofListInt (izShift k as) = Polynomial.X ^ k * ofListInt as
  | 0, _ => by simp [izShift]
  | k + 1, as => by
    simp only [izShift, ofListInt, map_zero, zero_add, ofListInt_izShift k as, pow_succ']
    ring

private def izTake : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, [] => 0 :: izTake n []
  | n + 1, a :: as => a :: izTake n as

private lemma izTake_getD :
    ∀ (M : ℕ) (as : List ℤ) {k : ℕ}, k < M → (izTake M as).getD k 0 = as.getD k 0
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, [], 0, _ => rfl
  | M + 1, [], _ + 1, hk => izTake_getD M [] (Nat.lt_of_succ_lt_succ hk)
  | _ + 1, _ :: _, 0, _ => rfl
  | M + 1, _ :: as, _ + 1, hk => izTake_getD M as (Nat.lt_of_succ_lt_succ hk)

private def izSumRange (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => izAdd (izSumRange f n) (f n)

private lemma ofListInt_izSumRange (f : ℕ → List ℤ) :
    ∀ n : ℕ, ofListInt (izSumRange f n) = (Finset.range n).sum fun j => ofListInt (f j)
  | 0 => by simp [izSumRange, ofListInt]
  | n + 1 => by rw [izSumRange, ofListInt_izAdd, ofListInt_izSumRange f n, Finset.sum_range_succ]

private def izProd (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => izMul (izProd f n) (f (n + 1))

private lemma ofListInt_izProd (f : ℕ → List ℤ) :
    ∀ n : ℕ, ofListInt (izProd f n) = (Finset.Icc 1 n).prod fun k => ofListInt (f k)
  | 0 => by simp [izProd, ofListInt]
  | n + 1 => by
    rw [izProd, ofListInt_izMul, ofListInt_izProd f n,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

private def izTermNum (j : ℕ) : List ℤ :=
  izProd (fun k => [(k : ℤ), ((j - k + 1 : ℕ) : ℤ)]) j

private def izTermDen (j : ℕ) : List ℤ :=
  izProd (fun k => [1, (k : ℤ), ((j - k + 1 : ℕ) : ℤ)]) j

private lemma termSeries_iz_approx {j : ℕ} (hj : j < 9) (tL : List ℤ)
    (hid : izTake (9 - j) (izMul (izTermDen j) tL) = izTake (9 - j) (izTermNum j)) :
    PowerSeries.X ^ 9 ∣
      (termSeries j - ((ofListInt (izShift j tL) : Polynomial ℤ) : PowerSeries ℤ)) := by
  set D : Polynomial ℤ := ofListInt (izTermDen j)
  have hD_eq : D = (Finset.Icc 1 j).prod fun k =>
      1 + Polynomial.C (k : ℤ) * Polynomial.X +
        Polynomial.C ((j - k + 1 : ℕ) : ℤ) * Polynomial.X ^ 2 := by
    change ofListInt (izTermDen j) = _
    rw [izTermDen, ofListInt_izProd]
    refine Finset.prod_congr rfl (fun _ _ => ?_)
    simp only [ofListInt, map_one, mul_zero, add_zero]
    ring
  have hN_eq : ofListInt (izTermNum j) = treeRowPoly j := by
    rw [izTermNum, ofListInt_izProd]
    unfold treeRowPoly
    refine Finset.prod_congr rfl (fun _ _ => ?_)
    simp only [ofListInt, mul_zero, add_zero]
    ring
  have hu : PowerSeries.coeff 0 (D : PowerSeries ℤ) = 1 := by
    rw [poly_coe_coeff_zero, hD_eq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one (fun _ _ => by simp)
  have hDterm : (D : PowerSeries ℤ) * termSeries j =
      PowerSeries.X ^ j * (treeRowPoly j : PowerSeries ℤ) := by
    rw [termSeries_eq_treeRowPoly]
    have hDcoe : (D : PowerSeries ℤ) = (Finset.Icc 1 j).prod fun k =>
        1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
          PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2 := by
      rw [hD_eq, poly_coe_prod]
      exact Finset.prod_congr rfl (fun _ _ => by
        simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_X, Polynomial.coe_pow])
    have hcancel : (D : PowerSeries ℤ) *
        ((Finset.Icc 1 j).prod fun k =>
          Ring.inverse (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
            PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2)) = 1 := by
      rw [hDcoe, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun _ _ =>
        mul_ringInverse_of_coeff_zero_one (coeff_zero_quadDen _ _))
    calc
      (D : PowerSeries ℤ) *
          (PowerSeries.X ^ j * (treeRowPoly j : PowerSeries ℤ) *
            ((Finset.Icc 1 j).prod fun k =>
              Ring.inverse (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
                PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2)))
          = PowerSeries.X ^ j * (treeRowPoly j : PowerSeries ℤ) *
              ((D : PowerSeries ℤ) *
                ((Finset.Icc 1 j).prod fun k =>
                  Ring.inverse (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
                    PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2))) := by ring
      _ = PowerSeries.X ^ j * (treeRowPoly j : PowerSeries ℤ) := by rw [hcancel, mul_one]
  have hdvdD : PowerSeries.X ^ 9 ∣
      ((D : PowerSeries ℤ) *
        (termSeries j - ((ofListInt (izShift j tL) : Polynomial ℤ) : PowerSeries ℤ))) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hform : (D : PowerSeries ℤ) *
        (termSeries j - ((ofListInt (izShift j tL) : Polynomial ℤ) : PowerSeries ℤ)) =
        PowerSeries.X ^ j *
          ((ofListInt (izTermNum j) - ofListInt (izMul (izTermDen j) tL) : Polynomial ℤ) :
            PowerSeries ℤ) := by
      rw [mul_sub, hDterm, ← hN_eq, ofListInt_izShift, ofListInt_izMul, Polynomial.coe_sub,
        Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [hform, PowerSeries.coeff_X_pow_mul']
    split_ifs with hjm
    · rw [Polynomial.coeff_coe, Polynomial.coeff_sub, coeff_ofListInt, coeff_ofListInt,
        ← izTake_getD (9 - j) (izTermNum j) (by omega),
        ← izTake_getD (9 - j) (izMul (izTermDen j) tL) (by omega), hid, sub_self]
    · rfl
  rcases hdvdD with ⟨Q, hQ⟩
  refine ⟨Ring.inverse (D : PowerSeries ℤ) * Q, ?_⟩
  apply eq_of_mul_left_coeff_zero_one hu
  rw [hQ]
  calc
    PowerSeries.X ^ 9 * Q
        = PowerSeries.X ^ 9 * ((D : PowerSeries ℤ) * Ring.inverse (D : PowerSeries ℤ) * Q) := by
          rw [mul_ringInverse_of_coeff_zero_one hu, one_mul]
    _ = (D : PowerSeries ℤ) * (PowerSeries.X ^ 9 * (Ring.inverse (D : PowerSeries ℤ) * Q)) := by
          ring

/-- Exact initial terms `a(0)` through `a(8)` of OEIS A363110:
`1, 1, 2, 4, 10, 28, 88, 306, 1158`. -/
theorem seqA_initial_values :
    seqA 0 = 1 ∧ seqA 1 = 1 ∧ seqA 2 = 2 ∧ seqA 3 = 4 ∧ seqA 4 = 10 ∧
      seqA 5 = 28 ∧ seqA 6 = 88 ∧ seqA 7 = 306 ∧ seqA 8 = 1158 := by
  let tL : ℕ → List ℤ
    | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [1, 0, -1, 1, 0, -1, 1, 0]
    | 2 => [2, -1, -5, 10, -4, -11, 13]
    | 3 => [6, -10, -16, 80, -110, 26]
    | 4 => [24, -86, 49, 414, -1357]
    | 5 => [120, -756, 2064, -2436]
    | 6 => [720, -7092, 36448]
    | 7 => [5040, -71856]
    | 8 => [40320]
    | _ => []
  have hts : ∀ j ∈ Finset.range 9,
      PowerSeries.X ^ 9 ∣
        (termSeries j - ((ofListInt (izShift j (tL j)) : Polynomial ℤ) : PowerSeries ℤ)) := by
    intro j hj
    have := Finset.mem_range.mp hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact termSeries_iz_approx (by omega) _ rfl
  have hsum : PowerSeries.X ^ 9 ∣
      ((Finset.range 9).sum termSeries -
        ((ofListInt (izSumRange (fun j => izShift j (tL j)) 9) : Polynomial ℤ) :
          PowerSeries ℤ)) := by
    rw [ofListInt_izSumRange, poly_coe_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum hts
  have htab : izSumRange (fun j => izShift j (tL j)) 9 =
      [1, 1, 2, 4, 10, 28, 88, 306, 1158] := rfl
  have hval : ∀ n < 9, seqA n = ([1, 1, 2, 4, 10, 28, 88, 306, 1158] : List ℤ).getD n 0 := by
    intro n hn
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hsum) n hn
    rw [map_sub, Polynomial.coeff_coe, htab, coeff_ofListInt] at h0
    have hc := coeff_ogfA_eq_sum (n := n) (M := 9) hn
    rw [ogfA, PowerSeries.coeff_mk] at hc
    rw [hc, sub_eq_zero.mp h0]
  exact ⟨hval 0 (by omega), hval 1 (by omega), hval 2 (by omega), hval 3 (by omega),
    hval 4 (by omega), hval 5 (by omega), hval 6 (by omega), hval 7 (by omega),
    hval 8 (by omega)⟩

end OeisA363110

end
