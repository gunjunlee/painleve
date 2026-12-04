import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring

/-! The Hasse coefficient at a nodal cubic in prime characteristic. -/

namespace Painleve

open Polynomial

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

/-- In degree below `2p-1`, translation preserves the coefficient of degree `p-1`. -/
theorem nodal_coeff_translate (hp : p.Prime) (f : K[X]) (r : K)
    (hdeg : f.natDegree < 2*p-1) :
    (taylor r f).coeff (p-1) = f.coeff (p-1) := by
  have hp0 := hp.pos
  have hd : hasseDeriv (p-1) f = C (f.coeff (p-1)) := by
    ext i
    cases i with
    | zero => simp [hasseDeriv_coeff]
    | succ i =>
      rw [hasseDeriv_coeff, coeff_C]
      simp only [Nat.succ_ne_zero, if_false]
      by_cases ht : i.succ + (p-1) ≤ f.natDegree
      · have hdiv := hp.dvd_choose (a := p-1) (b := i.succ + (p-1))
                          (by omega) (by omega) (by omega)
        rw [(CharP.cast_eq_zero_iff K p _).2 hdiv, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [taylor_coeff, hd, eval_C]

/-- For `m=(p-1)/2`, the nodal cubic with double root `r` has
Hasse coefficient `(12*r)^m`. -/
theorem nodal_hasse_coefficient (hp : p.Prime) (hp5 : 5 < p) (r : K) :
    ((C 4 * (X - C r)^2 * (X + C (2*r))) ^ ((p-1)/2)).coeff (p-1) =
      (12*r)^((p-1)/2) := by
  let m := (p-1)/2
  let f : K[X] := C 4 * (X - C r)^2 * (X + C (2*r))
  change (f^m).coeff (p-1) = (12*r)^m
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hm : 2*m = p-1 := by dsimp [m]; omega
  have hf : f.natDegree ≤ 3 := by
    have hleft : (C (4:K) * (X-C r)^2).natDegree ≤ 2 := by
      simpa using natDegree_mul_le_of_le ((natDegree_C (4:K)).le)
        (natDegree_pow_le_of_le 2 (natDegree_X_sub_C_le r))
    simpa [f] using natDegree_mul_le_of_le hleft (natDegree_X_add_C (2*r)).le
  have hdeg : (f^m).natDegree < 2*p-1 := by
    have h := natDegree_pow_le_of_le m hf
    omega
  rw [← nodal_coeff_translate hp _ r hdeg]
  have htr : taylor r (f^m) = C ((4:K)^m) * (X^(p-1) * (X+C (3*r))^m) := by
    simp only [taylor_apply, f, pow_comp, mul_comp, sub_comp, add_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← pow_mul, hm, map_pow]
    have he : (X + C r + C (2*r) : K[X]) = X + C (3*r) := by
      rw [add_assoc, ← map_add]
      congr 2
      ring
    rw [he, mul_assoc]
  rw [htr, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_X_add_C_pow]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ← mul_pow]
  congr 1
  ring

/-- The Hasse coefficient is nonzero for a nodal fiber with distinct roots. -/
theorem nodal_hasse_coefficient_ne_zero (hp : p.Prime) (hp5 : 5 < p) {r : K} (hr : r ≠ 0) :
    ((C 4 * (X - C r)^2 * (X + C (2*r))) ^ ((p-1)/2)).coeff (p-1) ≠ 0 := by
  rw [nodal_hasse_coefficient hp hp5]
  apply pow_ne_zero
  apply mul_ne_zero _ hr
  have h2 : (2:K) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) ((CharP.cast_eq_zero_iff K p 2).1 h)
    omega
  have h3 : (3:K) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) ((CharP.cast_eq_zero_iff K p 3).1 h)
    omega
  rw [show (12:K) = 2*2*3 by ring]
  exact mul_ne_zero (mul_ne_zero h2 h2) h3

end Painleve
