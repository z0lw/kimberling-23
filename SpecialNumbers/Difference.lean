module

public import SpecialNumbers.Prefix
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bounded sequences and first-order differences

The lemmas below avoid asymptotic expansions of general recurrences. In
particular, a bounded scalar sequence with a repeated unit-modulus root
cannot carry the linearly growing part of a solution.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Difference
open Polynomial

variable {F : Type} [NormedField F]

def BoundedSeq (x : ℕ → F) : Prop := ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M

def diff (a : F) (x : ℕ → F) (n : ℕ) := x (n+1) - a * x n

theorem bounded_zero : BoundedSeq (0 : ℕ → F) :=
  ⟨0, fun _ => le_of_eq norm_zero⟩

theorem BoundedSeq.add {x y : ℕ → F} (hx : BoundedSeq x) (hy : BoundedSeq y) :
    BoundedSeq (x+y) := by
  obtain ⟨M, hm⟩ := hx
  obtain ⟨N, hn⟩ := hy
  exact ⟨M+N, fun n => (norm_add_le _ _).trans (add_le_add (hm n) (hn n))⟩

theorem BoundedSeq.shift_mul {x : ℕ → F} (hx : BoundedSeq x) (a : F) (k : ℕ) :
    BoundedSeq (fun n => a * x (n+k)) := by
  obtain ⟨M, hm⟩ := hx
  exact ⟨‖a‖ * M, fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)⟩

theorem bounded_of_contracting_diff {a : F} (ha : ‖a‖ < 1)
    {x : ℕ → F} (h : BoundedSeq (diff a x)) : BoundedSeq x := by
  obtain ⟨M, hM⟩ := h
  let B := max ‖x 0‖ (M / (1-‖a‖))
  have hB : M ≤ B * (1-‖a‖) :=
    (div_le_iff₀ (sub_pos.mpr ha)).mp (le_max_right _ _)
  refine ⟨B, ?_⟩
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have he : x (n+1) = diff a x n + a * x n := (sub_add_cancel _ _).symm
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith only [hM n, hB, mul_le_mul_of_nonneg_left ih (norm_nonneg a)]

theorem bounded_of_two_diffs {a b : F} (hne : a ≠ b) {x : ℕ → F}
    (ha : BoundedSeq (diff a x)) (hb : BoundedSeq (diff b x)) : BoundedSeq x := by
  obtain ⟨M, hm⟩ := ha
  obtain ⟨N, hn⟩ := hb
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨(N+M)/‖a-b‖, fun n => ?_⟩
  rw [le_div_iff₀ hp, ← norm_mul]
  have e : x n * (a-b) = diff b x n - diff a x n := by unfold diff; ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (hn n) (hm n))

theorem geometric {a : F} {x : ℕ → F} (hx : diff a x = 0) (n : ℕ) :
    x n = a^n * x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : x (n+1) = a * x n := sub_eq_zero.mp (congrFun hx n)
    rw [eq, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

theorem bounded_geometric {a : F} (ha : ‖a‖ ≤ 1)
    {x : ℕ → F} (hx : diff a x = 0) : BoundedSeq x := by
  refine ⟨‖x 0‖, fun n => ?_⟩
  rw [geometric hx n, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)

theorem zero_of_expanding {a : F} (ha : 1 < ‖a‖)
    {x : ℕ → F} (h : BoundedSeq x) (hx : diff a x = 0) : x = 0 := by
  obtain ⟨M, hm⟩ := h
  have z : x 0 = 0 := by
    by_contra ne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M/‖x 0‖) ha
    have hi := hm n
    rw [geometric hx n, norm_mul, norm_pow] at hi
    exact (not_lt_of_ge hi) ((div_lt_iff₀ (norm_pos_iff.mpr ne)).mp hn)
  funext n
  rw [geometric hx, z, mul_zero]
  rfl

theorem repeated_unit {a : ℂ} (ha : ‖a‖ = 1)
    {x : ℕ → ℂ} (h : BoundedSeq x) (hx : diff a (diff a x) = 0) : diff a x = 0 := by
  have formula (n : ℕ) : x (n+1) = a^(n+1) * x 0 + (n+1 : ℂ) * a^n * diff a x 0 := by
    induction n with
    | zero => simp [diff]
    | succ n ih =>
      have e : x (n+1+1) = diff a x (n+1) + a * x (n+1) := (sub_add_cancel _ _).symm
      rw [e, geometric hx (n+1), ih]
      push_cast
      simp only [pow_succ]
      ring
  have z : diff a x 0 = 0 := by
    by_contra ne
    obtain ⟨M, hm⟩ := h
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖x 0‖) / ‖diff a x 0‖)
    have hi := (norm_sub_le (x (n+1)) (a^(n+1) * x 0)).trans
      (add_le_add_left (hm (n+1)) _)
    have eq : x (n+1) - a^(n+1)*x 0 = ((n+1 : ℕ) : ℂ) * a^n * diff a x 0 := by
      rw [formula]; push_cast; ring
    rw [eq, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_pow,
      ha, one_pow, one_pow, one_mul, mul_one, Nat.cast_add, Nat.cast_one] at hi
    have pos := norm_pos_iff.mpr ne
    linarith [(div_lt_iff₀ pos).mp hn]
  funext n
  rw [geometric hx, z, mul_zero]
  rfl

end SpecialNumbers.Difference
end
