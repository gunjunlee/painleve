import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Evaluation of the weighted complete-intersection Hilbert series at one. -/

open Polynomial
open scoped BigOperators

namespace Painleve

private noncomputable def geometricSum (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range n, X ^ i

private theorem one_sub_X_mul_geometricSum (n : ℕ) :
    (1 - X) * geometricSum n = 1 - X^n := by
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
    rw [show geometricSum (n + 1) = geometricSum n + X^n by
      exact Finset.sum_range_succ _ _, mul_add, ih, pow_succ]
    ring

private theorem eval_one_geometricSum (n : ℕ) : (geometricSum n).eval 1 = (n : ℚ) := by
  simp [geometricSum, Polynomial.eval_finset_sum]

/-- The length encoded by a weighted Hilbert series with a regular
sequence of two homogeneous generators. -/
theorem weighted_hilbert_length (a b w₁ w₂ : ℕ) (H : ℚ[X])
    (h : (1 - X^w₁) * (1 - X^w₂) * H = (1 - X^a) * (1 - X^b)) :
    (w₁ : ℚ) * w₂ * H.eval 1 = (a : ℚ) * b := by
  have hX : (1 - X : ℚ[X]) ≠ 0 := by
    intro hzero
    have hc := congrArg (fun P : ℚ[X] => P.coeff 1) hzero
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_one] at hc
  have heq : geometricSum w₁ * geometricSum w₂ * H = geometricSum a * geometricSum b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hX)
    rw [← one_sub_X_mul_geometricSum w₁, ← one_sub_X_mul_geometricSum w₂,
      ← one_sub_X_mul_geometricSum a, ← one_sub_X_mul_geometricSum b] at h
    linear_combination h
  have hv := congrArg (fun P : ℚ[X] => P.eval 1) heq
  simpa only [eval_mul, eval_one_geometricSum] using hv

/-- The evaluation in weights two and three for the two Painlevé pole degrees. -/
theorem pole_hilbert_length (m : ℕ) (H : ℚ[X])
    (h : (1 - X^2) * (1 - X^3) * H = (1 - X^m) * (1 - X^(m+1))) :
    24 * H.eval 1 = ((2 * (m : ℚ) + 1)^2 - 1) := by
  have hv := weighted_hilbert_length m (m + 1) 2 3 H h
  push_cast at hv
  linear_combination 4 * hv

end Painleve
