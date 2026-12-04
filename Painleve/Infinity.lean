import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Ring

/-! The derivative with respect to (z) on the Laurent field at (z=t^{-2}). -/

open Function HahnSeries
open scoped BigOperators LaurentSeries

namespace Painleve

variable {K : Type*} [Field K]

/-- The operator `-(t³/2) d/dt` in the coordinate `z = t⁻²`. -/
noncomputable def derivativeAtInfinity (f : LaurentSeries K) : LaurentSeries K :=
  HahnSeries.single 3 (-1 / 2 : K) * LaurentSeries.derivative ℤ f

theorem coeff_derivativeAtInfinity (f : LaurentSeries K) (n : ℤ) :
    (derivativeAtInfinity f).coeff (n + 2) = (-((n : ℤ) : K) / 2) * f.coeff n := by
  rw [derivativeAtInfinity, show n + 2 = (n - 1) + 3 by omega, HahnSeries.coeff_single_mul_add]
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one, sub_add_cancel, zsmul_eq_mul]
  ring

theorem coeff_iterate_derivativeAtInfinity (k : ℕ) (f : LaurentSeries K) (n : ℤ) :
    ((derivativeAtInfinity^[k]) f).coeff (n + 2 * k) =
      (∏ i ∈ Finset.range k, (-(↑(n + 2 * (i : ℤ)) : K) / 2)) * f.coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', show n + 2 * ((k + 1 : ℕ) : ℤ) = n + 2 * k + 2 by omega,
      coeff_derivativeAtInfinity, ih, Finset.prod_range_succ]
    ring

/-- In odd characteristic, the (p)-fold derivative with respect to (z)
vanishes on the entire formal Laurent field at the square-root branch. -/
theorem iterate_derivativeAtInfinity_eq_zero (p : ℕ) [CharP K p]
    (hp : p.Prime) (hodd : 2 < p) (f : LaurentSeries K) :
    (derivativeAtInfinity^[p]) f = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  ext m
  let n : ℤ := m - 2 * p
  rw [show m = n + 2 * p by dsimp [n]; omega, coeff_iterate_derivativeAtInfinity,
    HahnSeries.coeff_zero]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide : 0 < 2) <|
      (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz)
  let a : ZMod p := -(n : ZMod p) / 2
  have ha : (n : ZMod p) + 2 * (a.val : ZMod p) = 0 := by
    rw [ZMod.natCast_zmod_val, mul_comm]
    simp [a, div_mul_cancel₀ _ htwo]
  have hb := congrArg (ZMod.castHom (dvd_refl p) K) ha
  simp only [map_add, map_mul, map_intCast, map_ofNat, map_natCast, map_zero] at hb
  have hi : (↑(n + 2 * (a.val : ℤ)) : K) = 0 := by
    push_cast
    exact hb
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr a.val_lt) (by rw [hi, neg_zero, zero_div]), zero_mul]

end Painleve
