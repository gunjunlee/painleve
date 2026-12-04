import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The normalized Painlevé I equation at infinity over a commutative ring. -/

open PowerSeries
open scoped BigOperators

namespace Painleve

variable {R : Type*} [CommRing R]

/-- The Euler derivation (t\,d/dt). -/
noncomputable def theta (Z : PowerSeries R) : PowerSeries R :=
  X * PowerSeries.derivative R Z

@[simp] theorem coeff_theta (n : ℕ) (Z : PowerSeries R) :
    coeff R n (theta Z) = (n : R) * coeff R n Z := by
  cases n <;> simp [theta, coeff_derivative, mul_comm]

/-- The normalized equation is `residual Z = 0`. -/
noncomputable def residual (Z : PowerSeries R) : PowerSeries R :=
  Z + Z * Z - X + X * (50 * theta (theta Z) - 2 * Z)

private def interior (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter fun ij => 0 < ij.1 ∧ 0 < ij.2

private theorem interior_lt {n : ℕ} {ij : ℕ × ℕ} (h : ij ∈ interior n) :
    ij.1 < n ∧ ij.2 < n := by
  obtain ⟨hs, hfst, hsnd⟩ := Finset.mem_filter.mp h
  have hadd := Finset.mem_antidiagonal.mp hs
  omega

/-- Integral coefficients of the normalized branch. -/
def coefficient (n : ℕ) : ℤ :=
  if n = 0 then 0
  else (if n = 1 then 1 else 0) - (50 * ((n - 1 : ℕ) : ℤ)^2 - 2) * coefficient (n - 1)
    - ∑ ij ∈ (interior n).attach, coefficient ij.val.1 * coefficient ij.val.2
termination_by n
decreasing_by
  · omega
  · exact (interior_lt ij.property).1
  · exact (interior_lt ij.property).2

private theorem coefficient_zero : coefficient 0 = 0 := by
  rw [coefficient]
  simp

private theorem coefficient_succ (n : ℕ) :
    coefficient (n + 1) = (if n + 1 = 1 then 1 else 0)
      - (50 * (n : ℤ)^2 - 2) * coefficient n
      - ∑ ij ∈ interior (n + 1), coefficient ij.1 * coefficient ij.2 := by
  rw [coefficient]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [Finset.sum_attach (interior (n + 1)) (fun ij => coefficient ij.1 * coefficient ij.2)]

@[simp] theorem coefficient_one : coefficient 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, coefficient_succ, coefficient_zero,
    show interior (0 + 1) = ∅ by decide]
  norm_num

/-- The canonical series is defined by reduction of its integer coefficients. -/
noncomputable def solution (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (coefficient n : R)

@[simp] theorem coeff_solution (n : ℕ) : coeff R n (solution R) = (coefficient n : R) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_solution : constantCoeff R (solution R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_solution, coefficient_zero]
  simp

theorem map_solution {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (solution R) = solution S := by
  ext n
  simp [coeff_map]

private theorem coeff_square (Z : PowerSeries R) (h0 : constantCoeff R Z = 0) (n : ℕ) :
    coeff R n (Z * Z) = ∑ ij ∈ interior n, coeff R ij.1 Z * coeff R ij.2 Z := by
  rw [coeff_mul]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ij ha hi
  have hindices : ij.1 = 0 ∨ ij.2 = 0 := by
    by_contra hn
    push_neg at hn
    exact hi (Finset.mem_filter.mpr ⟨ha, Nat.pos_of_ne_zero hn.1, Nat.pos_of_ne_zero hn.2⟩)
  rcases hindices with hi | hi <;> simp [hi, coeff_zero_eq_constantCoeff_apply, h0]

private theorem coeff_residual_succ (Z : PowerSeries R) (h0 : constantCoeff R Z = 0) (n : ℕ) :
    coeff R (n + 1) (residual Z) =
      coeff R (n + 1) Z + (∑ ij ∈ interior (n + 1), coeff R ij.1 Z * coeff R ij.2 Z)
      - (if n + 1 = 1 then 1 else 0) + (50 * (n : R)^2 - 2) * coeff R n Z := by
  simp only [residual, map_add, map_sub, coeff_square Z h0, coeff_X, coeff_succ_X_mul,
    coeff_theta]
  rw [show (50 : PowerSeries R) = C R 50 by exact (map_ofNat (C R) 50).symm,
    show (2 : PowerSeries R) = C R 2 by exact (map_ofNat (C R) 2).symm]
  rw [coeff_C_mul, coeff_C_mul, coeff_theta, coeff_theta]
  ring

theorem residual_solution : residual (solution R) = 0 := by
  ext n
  cases n with
  | zero => simp [residual, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_residual_succ _ constantCoeff_solution]
    simp only [coeff_solution, map_zero]
    rw [coefficient_succ]
    push_cast
    split_ifs <;> ring

/-- Uniqueness of the zero-constant-term solution over any commutative ring. -/
theorem eq_solution {Z : PowerSeries R} (h0 : constantCoeff R Z = 0) (h : residual Z = 0) :
    Z = solution R := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply, coefficient_zero] using h0
    | succ n =>
      have hz := coeff_residual_succ Z h0 n
      have hs := coeff_residual_succ (solution R) constantCoeff_solution n
      rw [h, map_zero] at hz
      rw [residual_solution, map_zero] at hs
      have hsum :
          (∑ ij ∈ interior (n + 1), coeff R ij.1 Z * coeff R ij.2 Z) =
          ∑ ij ∈ interior (n + 1), coeff R ij.1 (solution R) * coeff R ij.2 (solution R) := by
        apply Finset.sum_congr rfl
        intro ij hij
        obtain ⟨hfst, hsnd⟩ := interior_lt hij
        rw [ih _ hfst, ih _ hsnd]
      rw [hsum, ih n (Nat.lt_succ_self n)] at hz
      linear_combination hs - hz

@[simp] theorem theta_X : theta (X : PowerSeries R) = X := by simp [theta]

@[simp] theorem theta_natCast (n : ℕ) : theta (n : PowerSeries R) = 0 := by
  simp [theta]

@[simp] theorem theta_ofNat (n : ℕ) [n.AtLeastTwo] :
    theta (ofNat(n) : PowerSeries R) = 0 :=
  theta_natCast n

theorem theta_add (A B : PowerSeries R) : theta (A + B) = theta A + theta B := by
  simp [theta, mul_add]

theorem theta_sub (A B : PowerSeries R) : theta (A - B) = theta A - theta B := by
  simp [theta, mul_sub]

theorem theta_mul (A B : PowerSeries R) : theta (A * B) = theta A * B + A * theta B := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]
  ring

private theorem theta_pow (A : PowerSeries R) (n : ℕ) :
    theta (A ^ n) = (n : PowerSeries R) * A ^ (n - 1) * theta A := by
  simp only [theta, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The normalized Hamiltonian of the series. -/
noncomputable def hamiltonian (Z : PowerSeries R) : PowerSeries R :=
  -3 * X * (1 + 2 * Z - 10 * theta Z)^2 - 6 * Z^2 - 4 * Z^3

theorem hamiltonian_identity (Z : PowerSeries R) :
    3 * hamiltonian Z - 5 * theta (hamiltonian Z) - 6 * Z =
      -6 * (1 + 2 * Z - 10 * theta Z) * residual Z := by
  simp only [hamiltonian, residual, theta_sub, theta_add, theta_mul, theta_pow, theta_X,
    theta_ofNat, theta_natCast, map_neg, zero_mul, zero_add, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hzero : theta (1 : PowerSeries R) = 0 := by simpa using (theta_natCast (R := R) 1)
  have hneg : theta (-3 : PowerSeries R) = 0 := by simp [theta, ← map_ofNat (C R) 3]
  rw [hzero, hneg]
  ring

theorem coefficient_dvd (n : ℕ) : (5 * (n : ℤ) - 3) ∣ 6 * coefficient n := by
  have h := congrArg (coeff ℤ n) (hamiltonian_identity (solution ℤ))
  rw [residual_solution, mul_zero] at h
  simp only [map_sub, map_zero, coeff_solution] at h
  have hcoeff (k : ℕ) (Z : PowerSeries ℤ) :
      coeff ℤ n ((k : PowerSeries ℤ) * Z) = (k : ℤ) * coeff ℤ n Z := by
    rw [← map_natCast (C ℤ), coeff_C_mul]
  change coeff ℤ n ((3 : ℕ) * _) - coeff ℤ n ((5 : ℕ) * _) -
    coeff ℤ n ((6 : ℕ) * _) = 0 at h
  rw [hcoeff 3, hcoeff 5, hcoeff 6, coeff_theta, coeff_solution] at h
  simp only [Nat.cast_ofNat] at h
  refine ⟨-coeff ℤ n (hamiltonian (solution ℤ)), ?_⟩
  linear_combination -h

/-- A single identity tests a proposed rational solution after clearing its denominator. -/
theorem cleared_residual {P Q Z : PowerSeries R} (h : Q * Z = P) :
    Q^3 * residual Z =
      (1 - 2 * X) * P * Q^2 + P^2 * Q - X * Q^3
        + 50 * X * (Q * theta (theta P * Q - P * theta Q)
          - 2 * (theta P * Q - P * theta Q) * theta Q) := by
  have h₁ := congrArg theta h
  rw [theta_mul] at h₁
  have hN : theta P * Q - P * theta Q = Q^2 * theta Z := by
    rw [← h₁, ← h]
    ring
  have h₂ := congrArg theta hN
  rw [theta_mul, theta_pow] at h₂
  rw [h₂, hN, ← h]
  simp only [residual, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

theorem residual_X : residual (X : PowerSeries R) = 49 * X^2 := by
  simp only [residual, theta_X]
  ring

theorem solution_eq_X_of_49_eq_zero (h : (49 : R) = 0) : solution R = X := by
  symm
  apply eq_solution
  · simp
  · rw [residual_X, ← map_ofNat (C R) 49, h, map_zero, zero_mul]

theorem solution_mod_seven : solution (ZMod 7) = X :=
  solution_eq_X_of_49_eq_zero (by decide)

theorem solution_mod_forty_nine : solution (ZMod 49) = X :=
  solution_eq_X_of_49_eq_zero (by decide)

theorem coeff_two_mod_three_hundred_forty_three :
    coeff (ZMod 343) 2 (solution (ZMod 343)) = 294 := by
  rw [coeff_solution]
  have h : coefficient 2 = -49 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, coefficient_succ, coefficient_one,
      show interior (1 + 1) = {(1, 1)} by decide]
    norm_num
  rw [h]
  decide

theorem shifted_residual (Y : PowerSeries R) :
    residual (X + Y) = 49 * X^2 + Y + 50 * X * theta (theta Y) + Y * Y := by
  simp only [residual, theta_add, theta_X]
  ring

private def sevenExponent (n : ℕ) : ℕ := (n - 1) / 7 + 2

/-- The integral coefficients beyond the linear term have linearly growing
seven-adic valuation. -/
theorem seven_power_dvd_coefficient (n : ℕ) (hn : 2 ≤ n) :
    (7 : ℤ)^((n - 1) / 7 + 2) ∣ coefficient n := by
  let Y := solution ℤ - X
  let a := fun k => coeff ℤ k Y
  have hy0 : constantCoeff ℤ Y = 0 := by simp [Y]
  have ha1 : a 1 = 0 := by simp [a, Y, coeff_one_X]
  have ha (k : ℕ) (hk : 2 ≤ k) : a k = coefficient k := by
    have hne : k ≠ 1 := by omega
    simp [a, Y, coeff_X, hne]
  have hsum (k : ℕ) :
      coeff ℤ k (Y * Y) = ∑ ij ∈ interior k, a ij.1 * a ij.2 :=
    coeff_square _ hy0 _
  have hrec (k : ℕ) :
      a (k + 1) = -(49 * (if k + 1 = 2 then 1 else 0) + 50 * (k : ℤ)^2 * a k
        + ∑ ij ∈ interior (k + 1), a ij.1 * a ij.2) := by
    have hz : X + Y = solution ℤ := by dsimp [Y]; ring
    have hh := congrArg (coeff ℤ (k + 1)) (shifted_residual Y)
    rw [hz, residual_solution, map_zero] at hh
    have h50 : (50 : PowerSeries ℤ) * X * theta (theta Y) =
        X * (C ℤ 50 * theta (theta Y)) := by rw [map_ofNat]; ring
    rw [h50, ← map_ofNat (C ℤ) 49] at hh
    simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_succ_X_mul, coeff_theta, hsum] at hh
    change 0 = 49 * (if k + 1 = 2 then 1 else 0) + a (k + 1) +
      50 * ((k : ℤ) * ((k : ℤ) * a k)) + _ at hh
    linear_combination -hh
  rw [← ha n hn]
  change (7 : ℤ)^sevenExponent n ∣ a n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hrec, dvd_neg]
    apply dvd_add
    · apply dvd_add
      · split_ifs with hk
        · have hk' : k = 1 := by omega
          subst k
          norm_num [sevenExponent]
        · simp
      · by_cases hk : k = 1
        · simp [hk, ha1]
        · have hk2 : 2 ≤ k := by omega
          have hprev := ih k (Nat.lt_succ_self k) hk2
          by_cases hr : k % 7 = 0
          · have hk7 : (7 : ℤ) ∣ (k : ℤ) := by
              exact_mod_cast Nat.dvd_of_mod_eq_zero hr
            have hprod := mul_dvd_mul (pow_dvd_pow_of_dvd hk7 2) hprev
            rw [← pow_add] at hprod
            have hexp : sevenExponent (k + 1) ≤ 2 + sevenExponent k := by
              unfold sevenExponent; omega
            rw [mul_assoc]
            exact (pow_dvd_pow _ hexp).trans (dvd_mul_of_dvd_right hprod 50)
          · have hexp : sevenExponent (k + 1) = sevenExponent k := by
              unfold sevenExponent; omega
            rw [hexp]
            exact dvd_mul_of_dvd_right hprev _
    · apply Finset.dvd_sum
      intro ij hij
      obtain ⟨hij, hi, hj⟩ := Finset.mem_filter.mp hij
      have hadd := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 = 1 ∨ ij.2 = 1
      · rcases h1 with h1 | h1 <;> simp [h1, ha1]
      · push_neg at h1
        have hprod := mul_dvd_mul (ih ij.1 (by omega) (by omega)) (ih ij.2 (by omega) (by omega))
        rw [← pow_add] at hprod
        have hexp : sevenExponent (k + 1) ≤ sevenExponent ij.1 + sevenExponent ij.2 := by
          unfold sevenExponent; omega
        exact (pow_dvd_pow _ hexp).trans hprod

/-- At every power of seven, the reduced branch is a polynomial. -/
theorem solution_mod_seven_pow (e : ℕ) :
    ∃ P : Polynomial (ZMod (7^e)), (P : PowerSeries (ZMod (7^e))) = solution (ZMod (7^e)) := by
  refine ⟨∑ n ∈ Finset.range (7 * e + 2),
    Polynomial.monomial n (coeff (ZMod (7^e)) n (solution (ZMod (7^e)))), ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [coeff_solution, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
    have hge : 7 * e + 2 ≤ n := by simpa using hn
    exact (pow_dvd_pow _ (by omega : e ≤ (n - 1) / 7 + 2)).trans
      (seven_power_dvd_coefficient n (by omega))

/-- A rational identity in formal power series over the field with eleven elements. -/
theorem solution_mod_eleven :
    solution (ZMod 11) * (1 + 3 * X)^2 = X * (1 + X) := by
  let t : PowerSeries (ZMod 11) := X
  let P := t * (1 + t)
  let Q := (1 + 3 * t)^2
  have hQ : constantCoeff (ZMod 11) Q = 1 := by simp [Q, t]
  let Qinv := PowerSeries.invOfUnit Q 1
  have hu : Q * Qinv = 1 := PowerSeries.mul_invOfUnit Q 1 hQ
  let Z := P * Qinv
  have hp : Q * Z = P := by
    calc
      Q * Z = P * (Q * Qinv) := by dsimp [Z]; ring
      _ = P := by rw [hu, mul_one]
  have hz : constantCoeff (ZMod 11) Z = 0 := by simp [Z, P, t, Qinv]
  have hzero : theta (1 : PowerSeries (ZMod 11)) = 0 := by
    simpa using (theta_natCast (R := ZMod 11) 1)
  have hthetaP : theta P = t + 2 * t^2 := by
    dsimp [P, t]
    simp only [theta_mul, theta_add, theta_X, hzero, zero_add]
    ring
  have hthetaQ : theta Q = 6 * t + 18 * t^2 := by
    dsimp [Q, t]
    simp only [theta_pow, theta_mul, theta_add, theta_X, theta_ofNat, hzero,
      zero_add, zero_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hN : theta P * Q - P * theta Q = t + 2 * t^2 - 3 * t^3 := by
    rw [hthetaP, hthetaQ]
    dsimp [P, Q]
    ring
  have hthetaN : theta (t + 2 * t^2 - 3 * t^3) = t + 4 * t^2 - 9 * t^3 := by
    dsimp [t]
    simp only [theta_pow, theta_mul, theta_add, theta_sub, theta_X, theta_ofNat,
      zero_add, zero_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hc : (11 : PowerSeries (ZMod 11)) = 0 := by
    rw [← map_ofNat (C (ZMod 11)) 11, show (11 : ZMod 11) = 0 by decide, map_zero]
  have hr : Q^3 * residual Z = 0 := by
    rw [cleared_residual hp, hN, hthetaN, hthetaQ]
    change (1 - 2 * t) * P * Q^2 + P^2 * Q - t * Q^3 +
      50 * t * (Q * (t + 4 * t^2 - 9 * t^3) - 2 * (t + 2 * t^2 - 3 * t^3) *
        (6 * t + 18 * t^2)) = 0
    dsimp [P, Q]
    linear_combination (4 * t^2 - 17 * t^3 - 208 * t^4 - 366 * t^5 - 36 * t^6 - 81 * t^7) * hc
  have hr₀ : residual Z = 0 := by
    have hunit : Q^3 * (Qinv)^3 = 1 := by rw [← mul_pow, hu, one_pow]
    calc
      residual Z = (Q^3 * (Qinv)^3) * residual Z := by rw [hunit, one_mul]
      _ = (Qinv)^3 * (Q^3 * residual Z) := by ring
      _ = 0 := by rw [hr, mul_zero]
  rw [← eq_solution hz hr₀]
  exact (mul_comm Z Q).trans hp

/-- The denominator degree follows arithmetically from the pole intersection length. -/
theorem denominator_degree_of_pole_count {p d e : ℕ} (he : e ≤ 1)
    (h : 24 * (5 * d + 2 * e) = p^2 - 1) :
    2 * d = 2 * ((p^2 - 1) / 120) := by omega

end Painleve
