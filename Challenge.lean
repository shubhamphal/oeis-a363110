module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace OeisA363110

noncomputable def factorSeries (j k : ℕ) : PowerSeries ℤ :=
  (PowerSeries.C (k : ℤ) + PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X) *
    Ring.inverse
      (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
        PowerSeries.C ((j - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2)

noncomputable def termSeries (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ j * (Finset.Icc 1 j).prod (factorSeries j)

noncomputable def seqA (n : ℕ) : ℤ :=
  PowerSeries.coeff n ((Finset.range (n + 1)).sum termSeries)

noncomputable def ogfA : PowerSeries ℤ :=
  PowerSeries.mk seqA

noncomputable def ogfMod (m : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.map (Int.castRingHom (ZMod m)) ogfA

noncomputable def blockNumPoly (m a : ℕ) : Polynomial (ZMod m) :=
  Polynomial.X ^ a *
    ((Finset.Icc 1 a).prod fun k =>
      Polynomial.C (k : ZMod m) +
        Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X) *
    ((Finset.Icc (a + 1) m).prod fun k =>
      1 + Polynomial.C (k : ZMod m) * Polynomial.X +
        Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X ^ 2)

noncomputable def blockDenPoly (m a : ℕ) : Polynomial (ZMod m) :=
  ((Finset.Icc 1 m).prod fun k =>
    1 + Polynomial.C (k : ZMod m) * Polynomial.X +
      Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X ^ 2) -
    Polynomial.X ^ m *
      ((Finset.Icc 1 m).prod fun k =>
        Polynomial.C (k : ZMod m) +
          Polynomial.C ((a + 1 : ZMod m) - (k : ZMod m)) * Polynomial.X)

noncomputable def primeDenPoly (p : ℕ) : Polynomial (ZMod p) :=
  1 - (Finset.Icc (p - 1) (2 * p - 2)).sum fun j => Polynomial.X ^ j

noncomputable def primeNumPoly (p : ℕ) : Polynomial (ZMod p) :=
  (Finset.range p).sum (blockNumPoly p)

noncomputable def primeDenLiftPoly (p m : ℕ) : Polynomial (ZMod m) :=
  1 - (Finset.Icc (p - 1) (2 * p - 2)).sum fun j => Polynomial.X ^ j

noncomputable def cyclotomicThree (R : Type*) [CommRing R] : Polynomial R :=
  1 + Polynomial.X + Polynomial.X ^ 2

noncomputable def modFourNumPoly : Polynomial (ZMod 4) :=
  1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 +
    Polynomial.X ^ 5 + 2 * Polynomial.X ^ 7

noncomputable def modEightNumPoly : Polynomial (ZMod 8) :=
  1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 4 +
    Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 +
    2 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 11

noncomputable def modSixteenNumPoly : Polynomial (ZMod 16) :=
  1 + 4 * Polynomial.X + 11 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 +
    9 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 + 10 * Polynomial.X ^ 8 +
    10 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 11 + 8 * Polynomial.X ^ 12 +
    8 * Polynomial.X ^ 13

noncomputable def modThirtyTwoNumPoly : Polynomial (ZMod 32) :=
  1 + 6 * Polynomial.X + 22 * Polynomial.X ^ 2 + 27 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 4 +
    6 * Polynomial.X ^ 5 + 12 * Polynomial.X ^ 6 + 31 * Polynomial.X ^ 7 + 5 * Polynomial.X ^ 8 +
    4 * Polynomial.X ^ 9 + 20 * Polynomial.X ^ 10 + 13 * Polynomial.X ^ 11 +
    30 * Polynomial.X ^ 12 + 30 * Polynomial.X ^ 13 + 28 * Polynomial.X ^ 15 +
    8 * Polynomial.X ^ 16 + 8 * Polynomial.X ^ 17 + 16 * Polynomial.X ^ 19

noncomputable def modNineNumPoly : Polynomial (ZMod 9) :=
  1 + Polynomial.X + 3 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 5 + Polynomial.X ^ 7 +
    6 * Polynomial.X ^ 8

def IsPeriodicModFrom (m T n0 : ℕ) : Prop :=
  ∀ n : ℕ, n0 ≤ n → seqA (n + T) ≡ seqA n [ZMOD (m : ℤ)]

def IsMinimalPeriodMod (m T n0 : ℕ) : Prop :=
  0 < T ∧
    IsPeriodicModFrom m T n0 ∧
    (∀ T' : ℕ, 0 < T' → T' < T → ∀ N : ℕ, ¬ IsPeriodicModFrom m T' N) ∧
    (∀ n0' : ℕ, n0' < n0 → ¬ IsPeriodicModFrom m T n0')

noncomputable def treeRowPoly (n : ℕ) : Polynomial ℤ :=
  (Finset.Icc 1 n).prod fun k =>
    Polynomial.C (k : ℤ) + Polynomial.C ((n - k + 1 : ℕ) : ℤ) * Polynomial.X

noncomputable def paramTerm (R : Type*) [CommRing R] (u v : ℕ → R) (j : ℕ) : PowerSeries R :=
  PowerSeries.X ^ j *
    (Finset.Icc 1 j).prod fun k =>
      (PowerSeries.C (u k) + PowerSeries.C (v k) * PowerSeries.X) *
        Ring.inverse
          (1 + PowerSeries.C (u k) * PowerSeries.X + PowerSeries.C (v k) * PowerSeries.X ^ 2)

noncomputable def paramSeries (R : Type*) [CommRing R] (u v : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff n ((Finset.range (n + 1)).sum (paramTerm R u v))

theorem ogfMod_eq_sum_blocks {m : ℕ} (hm : 1 ≤ m) :
    ogfMod m =
      (Finset.range m).sum fun a =>
        (blockNumPoly m a : PowerSeries (ZMod m)) *
          Ring.inverse (blockDenPoly m a : PowerSeries (ZMod m)) := by
  sorry

theorem ogfMod_all_rational {m : ℕ} (hm : 1 ≤ m) :
    ∃ V U : Polynomial (ZMod m),
      V.coeff 0 = 1 ∧
        (V : PowerSeries (ZMod m)) * ogfMod m = (U : PowerSeries (ZMod m)) := by
  sorry

theorem blockDenPoly_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    blockDenPoly p a = primeDenPoly p := by
  sorry

theorem ogfMod_prime_rational {p : ℕ} (hp : p.Prime) :
    (primeDenPoly p : PowerSeries (ZMod p)) * ogfMod p =
      (primeNumPoly p : PowerSeries (ZMod p)) := by
  sorry

theorem primeNumPoly_natDegree_and_leadingCoeff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (primeNumPoly p).natDegree = 2 * p - 3 ∧
      (primeNumPoly p).leadingCoeff = (((p + 1) / 2 : ℕ) : ZMod p) ∧
      (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
  sorry

theorem seqA_mod_prime_recurrence {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hn : 2 * p - 2 ≤ n) :
    (seqA n : ZMod p) =
      (Finset.Icc (p - 1) (2 * p - 2)).sum fun j => (seqA (n - j) : ZMod p) := by
  sorry

theorem seqA_mod_prime_recurrence_sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (seqA (2 * p - 3) : ZMod p) -
        ((Finset.Icc (p - 1) (2 * p - 3)).sum fun j => (seqA (2 * p - 3 - j) : ZMod p)) =
      (((p + 1) / 2 : ℕ) : ZMod p) ∧
    (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
  sorry

theorem seqA_mod_prime_purely_periodic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ p ^ (2 * p - 2) ∧ IsPeriodicModFrom p T 0 := by
  sorry

theorem ogfMod_prime_pow_rational {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    ∃ Q : Polynomial (ZMod (p ^ r)),
      ((primeDenLiftPoly p (p ^ r) ^ (r * p ^ (r - 1)) : Polynomial (ZMod (p ^ r))) :
          PowerSeries (ZMod (p ^ r))) *
        ogfMod (p ^ r) =
      (Q : PowerSeries (ZMod (p ^ r))) := by
  sorry

theorem blockDenPoly_prime_pow_periodic {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (a : ℕ) :
    blockDenPoly (p ^ r) (a + p) = blockDenPoly (p ^ r) a := by
  sorry

theorem seqA_mod_prime_pow_explicit_period {p r T : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hdvd : primeDenPoly p ∣ (Polynomial.X ^ T - 1)) :
    ∃ N : ℕ, IsPeriodicModFrom (p ^ r) (T * p ^ (3 * r - 2)) N := by
  sorry

theorem seqA_mod_two_pow_periodic {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, IsPeriodicModFrom (2 ^ r) (3 * 2 ^ (3 * r - 2)) N := by
  sorry

theorem seqA_mod_all_ultimately_periodic {m : ℕ} (hm : 1 ≤ m) :
    ∃ T N : ℕ, 1 ≤ T ∧ IsPeriodicModFrom m T N := by
  sorry

theorem hanna_identity_one {R : Type*} [CommRing R] (b : R) :
    (1 - PowerSeries.X ^ 2) * paramSeries R (fun _ => b) (fun k => (k : R)) =
        1 + PowerSeries.C b * PowerSeries.X ∧
      paramSeries R (fun _ => b) (fun k => (k : R)) =
        (1 + PowerSeries.C b * PowerSeries.X) * Ring.inverse (1 - PowerSeries.X ^ 2) := by
  sorry

theorem hanna_identity_two {R : Type*} [CommRing R] (c : R) :
    (1 - PowerSeries.X) * paramSeries R (fun k => (k : R)) (fun _ => c) =
        1 + PowerSeries.C c * PowerSeries.X ^ 2 ∧
      paramSeries R (fun k => (k : R)) (fun _ => c) =
        (1 + PowerSeries.C c * PowerSeries.X ^ 2) * Ring.inverse (1 - PowerSeries.X) := by
  sorry

theorem hanna_identity_three {R : Type*} [CommRing R] (b c : R) :
    (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) *
        paramSeries R (fun k => b * (k : R)) (fun k => c * (k : R)) = 1 ∧
      paramSeries R (fun k => b * (k : R)) (fun k => c * (k : R)) =
        Ring.inverse
          (1 - PowerSeries.C b * PowerSeries.X - PowerSeries.C c * PowerSeries.X ^ 2) := by
  sorry

theorem quadratic_pairing_identity {R : Type*} [CommRing R] (a b : R) :
    (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
        (1 + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2) -
      Polynomial.X ^ 2 *
        (Polynomial.C a + Polynomial.C b * Polynomial.X) *
        (Polynomial.C b + Polynomial.C a * Polynomial.X) =
    1 + Polynomial.C (a + b) * (Polynomial.X + Polynomial.X ^ 2) := by
  sorry

theorem termSeries_eq_treeRowPoly (n : ℕ) :
    termSeries n =
      PowerSeries.X ^ n * (treeRowPoly n : PowerSeries ℤ) *
        (Finset.Icc 1 n).prod fun k =>
          Ring.inverse
            (1 + PowerSeries.C (k : ℤ) * PowerSeries.X +
              PowerSeries.C ((n - k + 1 : ℕ) : ℤ) * PowerSeries.X ^ 2) := by
  sorry

theorem treeRowPoly_properties (n : ℕ) :
    (treeRowPoly n).eval 1 = (n + 1 : ℤ) ^ n ∧
      (treeRowPoly n).coeff 0 = (n.factorial : ℤ) ∧
      (treeRowPoly n).coeff n = (n.factorial : ℤ) ∧
      (∀ k : ℕ, k ≤ n → (treeRowPoly n).coeff (n - k) = (treeRowPoly n).coeff k) ∧
      (∀ k : ℕ, k ≤ n → 0 < (treeRowPoly n).coeff k) := by
  sorry

theorem ogfMod_thirtyTwo_rational :
    ((cyclotomicThree (ZMod 32) ^ 5 : Polynomial (ZMod 32)) : PowerSeries (ZMod 32)) *
        ogfMod 32 =
      (modThirtyTwoNumPoly : PowerSeries (ZMod 32)) := by
  sorry

theorem ogfMod_sixteen_rational :
    ((cyclotomicThree (ZMod 16) ^ 3 : Polynomial (ZMod 16)) : PowerSeries (ZMod 16)) *
        ogfMod 16 =
      (modSixteenNumPoly : PowerSeries (ZMod 16)) := by
  sorry

theorem ogfMod_eight_rational :
    ((cyclotomicThree (ZMod 8) ^ 3 : Polynomial (ZMod 8)) : PowerSeries (ZMod 8)) * ogfMod 8 =
      (modEightNumPoly : PowerSeries (ZMod 8)) := by
  sorry

theorem ogfMod_four_rational :
    ((cyclotomicThree (ZMod 4) ^ 2 : Polynomial (ZMod 4)) : PowerSeries (ZMod 4)) * ogfMod 4 =
      (modFourNumPoly : PowerSeries (ZMod 4)) := by
  sorry

theorem ogfMod_two_eq :
    ogfMod 2 = ((1 + Polynomial.X : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
  sorry

theorem seqA_even_of_two_le {n : ℕ} (hn : 2 ≤ n) : (2 : ℤ) ∣ seqA n := by
  sorry

theorem seqA_mod_two_minimal_period : IsMinimalPeriodMod 2 1 2 := by
  sorry

theorem seqA_mod_four_minimal_period : IsMinimalPeriodMod 4 6 4 := by
  sorry

theorem seqA_mod_eight_minimal_period : IsMinimalPeriodMod 8 12 6 := by
  sorry

theorem seqA_mod_sixteen_minimal_period : IsMinimalPeriodMod 16 24 8 := by
  sorry

theorem seqA_mod_thirtyTwo_minimal_period : IsMinimalPeriodMod 32 48 10 := by
  sorry

theorem hanna_conjecture_one (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ∈ ({0, 5} : Finset ℕ)) :
    seqA (6 * n + k) ≡ 0 [ZMOD 4] := by
  sorry

theorem hanna_conjecture_two (n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    seqA (6 * n + k) ≡ 2 [ZMOD 4] := by
  sorry

theorem hanna_conjectures :
    (∀ n : ℕ, 0 < n → ∀ k ∈ ({0, 5} : Finset ℕ), seqA (6 * n + k) ≡ 0 [ZMOD 4]) ∧
      (∀ n : ℕ, 0 < n → ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), seqA (6 * n + k) ≡ 2 [ZMOD 4]) := by
  sorry

theorem seqA_six_mul_add_five_mod_sixteen (n : ℕ) (hn : 0 < n) :
    seqA (6 * n + 5) ≡ 8 [ZMOD 16] := by
  sorry

theorem padicValInt_two_seqA_one_to_four (n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    padicValInt 2 (seqA (6 * n + k)) = 1 := by
  sorry

theorem padicValInt_two_seqA_five (n : ℕ) (hn : 0 < n) :
    padicValInt 2 (seqA (6 * n + 5)) = 3 := by
  sorry

theorem padicValInt_two_seqA_twelve_mul (n : ℕ) (hn : 0 < n) :
    padicValInt 2 (seqA (12 * n)) = 2 := by
  sorry

theorem padicValInt_two_seqA_twentyFour_add_six (n : ℕ) :
    padicValInt 2 (seqA (24 * n + 6)) = 3 := by
  sorry

theorem padicValInt_two_seqA_fortyEight_add_fortyTwo (n : ℕ) :
    padicValInt 2 (seqA (48 * n + 42)) = 4 := by
  sorry

theorem thirtyTwo_dvd_seqA_fortyEight_add_eighteen (n : ℕ) :
    (32 : ℤ) ∣ seqA (48 * n + 18) := by
  sorry

theorem ogfMod_nine_rational :
    ((primeDenLiftPoly 3 9 ^ 2 : Polynomial (ZMod 9)) : PowerSeries (ZMod 9)) * ogfMod 9 =
      (modNineNumPoly : PowerSeries (ZMod 9)) := by
  sorry

theorem seqA_mod_nine_minimal_period : IsMinimalPeriodMod 9 72 1 := by
  sorry

theorem ogfMod_three_rational :
    ((1 - Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4 : Polynomial (ZMod 3)) :
        PowerSeries (ZMod 3)) * ogfMod 3 =
      ((1 + Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 : Polynomial (ZMod 3)) :
        PowerSeries (ZMod 3)) := by
  sorry

theorem seqA_mod_three_minimal_period : IsMinimalPeriodMod 3 24 0 := by
  sorry

theorem seqA_mod_three_zero_count :
    ((Finset.range 24).filter fun n => seqA n ≡ 0 [ZMOD 3]).card = 8 := by
  sorry

theorem seqA_mod_three_pow_periodic {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, IsPeriodicModFrom (3 ^ r) (24 * 3 ^ (3 * r - 2)) N := by
  sorry

theorem ogfMod_five_rational :
    (primeDenPoly 5 : PowerSeries (ZMod 5)) * ogfMod 5 =
      ((1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 +
          Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 7 : Polynomial (ZMod 5)) :
        PowerSeries (ZMod 5)) := by
  sorry

theorem seqA_mod_five_minimal_period : IsMinimalPeriodMod 5 120 0 := by
  sorry

theorem seqA_mod_five_zero_count :
    ((Finset.range 120).filter fun n => seqA n ≡ 0 [ZMOD 5]).card = 24 := by
  sorry

theorem seqA_mod_five_pow_periodic {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, IsPeriodicModFrom (5 ^ r) (120 * 5 ^ (3 * r - 2)) N := by
  sorry

theorem seqA_ne_zero_of_mod_fortyEight {n : ℕ} (hmod : n % 48 ≠ 18) : seqA n ≠ 0 := by
  sorry

theorem seqA_ne_zero_of_mod_twoForty {n : ℕ} (hmod : n % 240 ≠ 210) : seqA n ≠ 0 := by
  sorry

theorem seqA_initial_values :
    seqA 0 = 1 ∧ seqA 1 = 1 ∧ seqA 2 = 2 ∧ seqA 3 = 4 ∧ seqA 4 = 10 ∧
      seqA 5 = 28 ∧ seqA 6 = 88 ∧ seqA 7 = 306 ∧ seqA 8 = 1158 := by
  sorry

end OeisA363110

end
