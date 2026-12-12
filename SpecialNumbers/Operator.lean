module

public import SpecialNumbers.Difference

/-!
# Polynomial filters on sequences of algebraic numbers

All filter coefficients are in the algebraic closure of the rationals
inside the complex numbers. Bounded error is preserved by every filter.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Difference
open Polynomial

abbrev A := ↥(algebraicClosure ℚ ℂ)
abbrev inc : A →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val

def next : Module.End A (ℕ → A) where
  toFun x i := x (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (p : A[X]) (x : ℕ → A) : ℕ → A := (aeval next p) x

theorem next_pow (x : ℕ → A) (n i : ℕ) : (next^n) x i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (next^n) x (i+1) = _
    rw [ih]
    congr 1
    omega

theorem act_monomial (c : A) (k : ℕ) (x : ℕ → A) (n : ℕ) :
    act (monomial k c) x n = c * x (n+k) := by
  simp only [act, aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
    LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul, next_pow]

theorem act_C (c : A) (x : ℕ → A) (i : ℕ) : act (C c) x i = c * x i := by
  simp only [act, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul]

theorem act_add (p q : A[X]) (x : ℕ → A) : act (p+q) x = act p x + act q x := by
  simp [act]

theorem act_mul (p q : A[X]) (x : ℕ → A) : act (p*q) x = act p (act q x) := by
  rw [act, map_mul, mul_apply_eq_comp]
  rfl

theorem act_linear (a : A) (x : ℕ → A) : act (X-C a) x = diff a x := by
  funext n
  rw [act, map_sub, LinearMap.sub_apply, aeval_X]
  change x (n+1) - act (C a) x n = _
  rw [act_C]
  rfl

theorem zero_of_const {q : A[X]} (hq : q ≠ 0) (hd : q.natDegree = 0)
    {x : ℕ → A} (hx : act q x = 0) : x = 0 := by
  have hc : q.coeff 0 ≠ 0 := by
    intro h
    exact hq ((eq_C_of_natDegree_eq_zero hd).trans (by rw [h, map_zero]))
  rw [eq_C_of_natDegree_eq_zero hd] at hx
  funext n
  have e := congrFun hx n
  rw [act_C, Pi.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_left hc

def residual (r : ℂ) (x y : ℕ → A) (n : ℕ) : ℂ := r * inc (x n) - inc (y n)

theorem residual_diff (r : ℂ) (x y : ℕ → A) (a : A) :
    residual r (diff a x) (diff a y) = diff (inc a) (residual r x y) := by
  funext n
  simp only [residual, diff, map_sub, map_mul]
  ring

theorem filter_bounded (p : A[X]) {r : ℂ} {x y : ℕ → A}
    (h : BoundedSeq (residual r x y)) : BoundedSeq (residual r (act p x) (act p y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : residual r (act (p+q) x) (act (p+q) y) =
        residual r (act p x) (act p y) + residual r (act q x) (act q y) := by
      funext n
      simp only [act_add, residual, Pi.add_apply, map_add]
      ring
    rw [e]
    exact hp.add hq
  | monomial k c =>
    have e : residual r (act (monomial k c) x) (act (monomial k c) y) =
        fun n => inc c * residual r x y (n+k) := by
      funext n
      simp only [residual, act_monomial, map_mul]
      ring
    rw [e]
    exact h.shift_mul _ _

theorem residual_faithful {r : ℂ} (hr : r ∉ algebraicClosure ℚ ℂ) {x y : ℕ → A}
    (h : residual r x y = 0) : x = 0 ∧ y = 0 := by
  have term (n : ℕ) : x n = 0 ∧ y n = 0 := by
    have e : r * inc (x n) = inc (y n) := sub_eq_zero.mp (congrFun h n)
    have hx : x n = 0 := by
      by_contra hne
      have hn : inc (x n) ≠ 0 := (map_ne_zero_iff inc inc.injective).mpr hne
      have eq : r = inc (y n / x n) := by
        rw [map_div₀, eq_div_iff hn]
        exact e
      exact hr (eq.symm ▸ (y n / x n).property)
    refine ⟨hx, inc.injective ?_⟩
    change inc (y n) = inc 0
    rw [← e, hx, map_zero, mul_zero]
  exact ⟨funext fun n => (term n).1, funext fun n => (term n).2⟩

/-- Cast an integral recurrence into the algebraic closure and annihilate the
    sequence by its characteristic polynomial in the shift operator. -/
theorem polynomial_of_integer_recurrence (u : ℕ → ℤ)
    (h : Recurrent (fun n => (u n : ℝ))) :
    ∃ p : A[X], p ≠ 0 ∧ act p (fun i => (u i : A)) = 0 := by
  obtain ⟨E, he⟩ := (integer_recurrence_iff u).mpr h
  let F : LinearRecurrence A := ⟨E.order, fun i => E.coeffs i⟩
  refine ⟨F.charPoly, F.charPoly_monic.ne_zero, ?_⟩
  funext n
  simp only [act, LinearRecurrence.charPoly, map_sub, map_sum, LinearMap.sub_apply,
    LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply, aeval_monomial,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul, next_pow, one_mul, Pi.zero_apply]
  apply sub_eq_zero.mpr
  have e := congrArg (fun z : ℤ => (z : A)) (he n)
  push_cast at e
  exact e

end SpecialNumbers.Difference
end
