import Painleve.NodalCoefficient
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nonvanishing of the two Cartier coefficients of a smooth cubic. -/

open Polynomial
open scoped Polynomial

namespace Painleve.Cubic

variable {K : Type*} [Field K]

/-- The quadratic remaining after moving a simple root of a cubic to zero. -/
noncomputable def quadratic (a b c : K) : K[X] :=
  C a + X * (C b + X * C c)

private theorem euler_coeff (P : K[X]) (n : ℕ) :
    (X * derivative P).coeff n = P.coeff n * (n : K) := by
  cases n <;> simp [coeff_X_mul, coeff_derivative]

private theorem quadratic_differential (a b c : K) (m : ℕ) :
    let U := quadratic a b c
    U * (X * derivative (U^m)) =
      C (m : K) * (X * (C b + X * C (2*c))) * U^m := by
  dsimp only
  have hd : derivative (quadratic a b c) = C b + X * C (2*c) := by
    simp [quadratic, derivative_mul, show C (2:K) = (2:K[X]) from map_ofNat _ 2]
    ring
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ, hd, pow_succ, Nat.cast_succ]
    ring

/-- If two adjacent coefficients vanish, the coefficient immediately below them
vanishes as well. Only indices below the middle of the power are needed. -/
private theorem quadratic_step (a b c : K) (hc : c ≠ 0) (m k : ℕ)
    [CharP K (2*m+1)] (hk : k < m)
    (h₁ : ((quadratic a b c)^m).coeff (k+1) = 0)
    (h₂ : ((quadratic a b c)^m).coeff (k+2) = 0) :
    ((quadratic a b c)^m).coeff k = 0 := by
  let U := quadratic a b c
  let Q := U^m
  let D := X * derivative Q
  change Q.coeff (k+1) = 0 at h₁
  change Q.coeff (k+2) = 0 at h₂
  change Q.coeff k = 0
  have h := quadratic_differential a b c m
  change U * D = C (m : K) * (X * (C b + X * C (2*c))) * Q at h
  have eqn : C a * D + X * (C b * D + X * (C c * D)) =
      C (m : K) * (X * (C b * Q + X * (C (2*c) * Q))) := by
    convert h using 1 <;> dsimp [U, quadratic] <;> ring
  apply_fun (fun P : K[X] => P.coeff (k+2)) at eqn
  simp only [coeff_add, coeff_C_mul, coeff_X_mul] at eqn
  dsimp only [D] at eqn
  simp only [euler_coeff, h₁, h₂, zero_mul, mul_zero, add_zero, zero_add] at eqn
  have hchar : 2 * (m : K) + 1 = 0 := by
    exact_mod_cast (show ((2*m+1 : ℕ) : K) = 0 from CharP.cast_eq_zero ..)
  have hne : (k : K) + 1 ≠ 0 := by
    intro hzero
    have hd := (CharP.cast_eq_zero_iff K (2*m+1) (k+1)).1 (by simpa using hzero)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hd
  have hz : c * Q.coeff k * ((k : K) + 1) = 0 := by
    linear_combination eqn + c * Q.coeff k * hchar
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)).resolve_left hc

/-- The middle two coefficients of a quadratic to power `m` cannot both
vanish in characteristic `2m+1` if both endpoint coefficients are nonzero. -/
theorem quadratic_middle (a b c : K) (ha : a ≠ 0) (hc : c ≠ 0)
    (m : ℕ) (hm : 0 < m) [CharP K (2*m+1)] :
    ((quadratic a b c)^m).coeff m ≠ 0 ∨
    ((quadratic a b c)^m).coeff (m-1) ≠ 0 := by
  by_contra! h
  let Q := (quadratic a b c)^m
  have descend (j : ℕ) (hj : j ≤ m-1) :
      Q.coeff (m-1-j) = 0 ∧ Q.coeff (m-j) = 0 := by
    induction j with
    | zero => simpa [Q] using And.intro h.2 h.1
    | succ j ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      let k := m-1-(j+1)
      have h₃ : k+1 = m-1-j := by dsimp [k]; omega
      have h₄ : k+2 = m-j := by dsimp [k]; omega
      have h₅ : m-(j+1) = m-1-j := by omega
      refine ⟨quadratic_step a b c hc m k (by dsimp [k]; omega) ?_ ?_, h₅ ▸ h₁⟩
      · rw [h₃]; exact h₁
      · rw [h₄]; exact h₂
  have hzero := (descend (m-1) le_rfl).1
  simp [Q, quadratic, coeff_zero_eq_eval_zero, ha] at hzero

/-- A cubic over a field of odd prime characteristic with a simple rational
root has at least one nonzero Cartier coefficient. Over an algebraically
closed field every squarefree cubic has such a root. -/
theorem smooth_cubic_coefficients {p : ℕ} [CharP K p] (hp : p.Prime) (hp2 : 2 < p)
    (F : K[X]) (hdeg : F.natDegree = 3) (r : K) (hr : F.eval r = 0)
    (hsimple : F.derivative.eval r ≠ 0) :
    (F^((p-1)/2)).coeff (p-1) ≠ 0 ∨ (F^((p-1)/2)).coeff (p-2) ≠ 0 := by
  let m := (p-1)/2
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have hm : p = 2*m+1 := by dsimp [m]; omega
  have hmpos : 0 < m := by omega
  let G := taylor r F
  have hgdeg : G.natDegree = 3 := by simpa [G] using hdeg
  have ha : G.coeff 1 ≠ 0 := by simpa [G, taylor_coeff_one] using hsimple
  have hc : G.coeff 3 ≠ 0 := by
    rw [← hgdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hgdeg)
  have hg0 : G.coeff 0 = 0 := by simpa [G] using hr
  let U := quadratic (G.coeff 1) (G.coeff 2) (G.coeff 3)
  have hG : G = X * U := by
    calc
      G = ∑ i ∈ Finset.range (G.natDegree + 1), C (G.coeff i) * X^i :=
        G.as_sum_range_C_mul_X_pow
      _ = X * U := by
        rw [hgdeg]
        simp [Finset.sum_range_succ, hg0, U, quadratic]
        ring
  have hFT : taylor r (F^m) = X^m * U^m := by
    rw [taylor_apply, pow_comp]
    change G^m = _
    rw [hG, mul_pow]
  by_contra! h
  have hfdeg : (F^m).natDegree ≤ m*3 := natDegree_pow_le_of_le m hdeg.le
  have hxdeg : (X * F^m).natDegree ≤ 1 + m*3 :=
    natDegree_mul_le_of_le natDegree_X.le hfdeg
  have h₁ : (taylor r (F^m)).coeff (p-1) = 0 :=
    (Painleve.nodal_coeff_translate hp _ r (by omega)).trans h.1
  have h₂ : (taylor r (X * F^m)).coeff (p-1) = 0 := by
    rw [Painleve.nodal_coeff_translate hp _ r (by omega),
      show p-1 = p-2+1 by omega, coeff_X_mul]
    exact h.2
  rw [taylor_mul, taylor_X, add_mul, coeff_add, coeff_C_mul, h₁, mul_zero, add_zero,
    show p-1 = p-2+1 by omega, coeff_X_mul] at h₂
  rw [hFT, coeff_X_pow_mul', if_pos (by omega : m ≤ p-1),
    show p-1-m = m by omega] at h₁
  rw [hFT, coeff_X_pow_mul', if_pos (by omega : m ≤ p-2),
    show p-2-m = m-1 by omega] at h₂
  haveI : CharP K (2*m+1) := hm ▸ (inferInstance : CharP K p)
  exact (quadratic_middle _ _ _ ha hc m hmpos).elim (· h₁) (· h₂)

/-- Over an algebraically closed field the squarefree cubic needs no specified
root. This is the smooth-fiber coefficient assertion in the degree proof. -/
theorem squarefree_cubic_coefficients [IsAlgClosed K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) (F : K[X]) (hdeg : F.natDegree = 3)
    (hsq : Squarefree F) :
    (F^((p-1)/2)).coeff (p-1) ≠ 0 ∨ (F^((p-1)/2)).coeff (p-2) ≠ 0 := by
  have hpos : F.degree ≠ 0 := by
    intro h
    have hz := natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root F hpos
  have hsep : F.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  exact smooth_cubic_coefficients hp hp2 F hdeg r hr
    (hsep.eval₂_derivative_ne_zero (RingHom.id K) hr)

end Painleve.Cubic
