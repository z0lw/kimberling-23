module

public import SpecialNumbers.Synchronized

/-!
# When a recurrence on the values forces the same recurrence on the indices

A nonzero integer defect would have to be too small in absolute value.
The two signed sums give a sharper threshold than the absolute sum.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Finset

def weight (E : LinearRecurrence ℤ) : ℝ :=
  max (∑ i, max (E.coeffs i : ℝ) 0) (1 + ∑ i, max (-(E.coeffs i : ℝ)) 0)

private theorem weighted_le {d : ℕ} (a x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (i : Fin d) :
    a i * x i ≤ max (a i) 0 := by
  rcases le_total 0 (a i) with pos | neg
  · exact (mul_le_of_le_one_right pos (hx i).2.le).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg neg (hx i).1).trans (le_max_right _ _)

private theorem weighted_lt {d : ℕ} (a x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) {s : ℝ} (hs : 0 < s)
    (bound : ∑ i, max (a i) 0 ≤ s) :
    ∑ i, a i * x i < s := by
  by_cases pos : ∃ i, 0 < a i
  · obtain ⟨i, hi⟩ := pos
    refine lt_of_lt_of_le (sum_lt_sum (fun j _ => weighted_le a x hx j) ?_) bound
    refine ⟨i, mem_univ i, ?_⟩
    rw [max_eq_left hi.le]
    exact mul_lt_of_lt_one_right hi (hx i).2
  · push Not at pos
    exact lt_of_le_of_lt (sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (pos i) (hx i).1) hs

theorem indices_forced {r : ℝ} {f : ℕ → ℕ} {E : LinearRecurrence ℤ}
    (hu : E.IsSolution (fun n => ⌊(f n:ℝ)*r⌋)) (h : weight E ≤ |r|) :
    E.IsSolution (fun n => (f n:ℤ)) := by
  intro n
  let x (i : ℕ) := Int.fract ((f i:ℝ)*r)
  let y (j : Fin E.order) := x (n+j.val)
  let a (j : Fin E.order) := (E.coeffs j : ℝ)
  have ey (j) : 0 ≤ y j ∧ y j < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have ex : 0 ≤ x (n+E.order) ∧ x (n+E.order) < 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨pos, neg⟩ := max_le_iff.mp h
  have ns : 0 ≤ ∑ j, max (-a j) 0 := sum_nonneg fun j _ => le_max_right _ _
  have hs : 0 < |r| := lt_of_lt_of_le (by dsimp [a] at ns; linarith) neg
  have ub := weighted_lt a y ey hs pos
  have lb : ∑ j, -(a j) * y j ≤ ∑ j, max (-a j) 0 :=
    sum_le_sum fun j _ => weighted_le (fun i => -a i) y ey j
  simp_rw [neg_mul, sum_neg_distrib] at lb
  let z : ℤ := (f (n+E.order) : ℤ) - ∑ j, E.coeffs j * (f (n+j.val):ℤ)
  have eq : (z:ℝ)*r = x (n+E.order) - ∑ j, a j * y j := by
    have e := congrArg (Int.cast (R := ℝ)) (hu n)
    simp only [Int.cast_sum, Int.cast_mul] at e
    unfold z y x a Int.fract
    push_cast
    simp_rw [sub_mul, sum_mul, mul_sub, sum_sub_distrib, mul_assoc]
    rw [e]
    ring
  have short : |(z:ℝ)*r| < |r| := by
    rw [eq, abs_lt]
    change 1 + ∑ j, max (-a j) 0 ≤ |r| at neg
    constructor <;> linarith
  suffices z = 0 from sub_eq_zero.mp this
  by_contra bad
  have big : 1 ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs bad
  rw [abs_mul] at short
  exact short.not_ge (le_mul_of_one_le_left hs.le big)

theorem algebraic_of_small_weight {r : ℝ} {f : ℕ → ℕ} {E : LinearRecurrence ℤ}
    (pos : ∀ i, 0 < f i) (mono : StrictMono f)
    (hu : E.IsSolution (fun n => ⌊(f n:ℝ)*r⌋)) (h : weight E ≤ |r|) :
    IsAlgebraic ℚ r :=
  (recurrent_indices_and_values_iff r).mp
    ⟨f, pos, mono, ⟨E, indices_forced hu h⟩, ⟨E, hu⟩⟩


def Ratio (b : ℕ) (r : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ StrictMono f ∧
    ∀ n, ⌊(f (n+1):ℝ) * r⌋ = (b:ℤ) * ⌊(f n:ℝ) * r⌋

theorem Ratio.special {r : ℝ} {b : ℕ} (h : Ratio b r) : Special r := by
  obtain ⟨f, hf, mono, eq⟩ := h
  refine ⟨f, hf, mono, (integer_recurrence_iff (fun n => ⌊(f n:ℝ)*r⌋)).mp
    ⟨⟨1, fun _ => (b:ℤ)⟩, ?_⟩⟩
  intro n
  simpa using eq n

theorem ratio_of_multiple {b m : ℕ} {r : ℝ} {z : ℤ}
    (hb : 1 < b) (hm : 0 < m) (he : (m:ℝ)*r = z) : Ratio b r := by
  let f := fun n : ℕ => m*b^n
  refine ⟨f, fun n => Nat.mul_pos hm (pow_pos (by omega) _),
    fun i j le => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb le) hm, ?_⟩
  have eq (n : ℕ) : ⌊(f n:ℝ) * r⌋ = z * (b:ℤ)^n := by
    have e : (f n:ℝ)*r = ((z * (b:ℤ)^n:ℤ):ℝ) := by
      unfold f
      push_cast
      rw [mul_right_comm, he]
    rw [e, Int.floor_intCast]
  intro n
  rw [eq, eq, pow_succ]
  ring

/-- At and beyond the magnitude b, the existence of a subsequence
with fixed integral ratio b is equivalent to rationality. -/
theorem fixed_ratio_iff_rational {b : ℕ} (hb : 1 < b) {r : ℝ} (hr : (b:ℝ) ≤ |r|) :
    (∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ StrictMono f ∧
      ∀ n, ⌊(f (n+1):ℝ) * r⌋ = (b:ℤ) * ⌊(f n:ℝ) * r⌋) ↔
    ∃ q : ℚ, (q:ℝ) = r := by
  have bp : (1:ℝ) < b := by exact_mod_cast hb
  constructor
  · rintro ⟨f, pos, _, eq⟩
    let E : LinearRecurrence ℤ := ⟨1, fun _ => b⟩
    have e : E.IsSolution (fun n => ⌊(f n:ℝ)*r⌋) := by
      intro i
      simpa [E] using eq i
    have hw : weight E ≤ |r| := by
      simp [weight, E, max_eq_left bp.le, hr]
    have steps (n : ℕ) : (f (n+1):ℝ) = (b:ℝ) * f n := by
      have z := indices_forced e hw n
      simp [E] at z
      exact_mod_cast z
    let x := fun i => Int.fract ((f i : ℝ) * r)
    have e0 (n : ℕ) : x n = x 0 * (b:ℝ)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have step : x (n+1) = x n * (b:ℝ) := by
          unfold x Int.fract
          rw [eq, Int.cast_mul, Int.cast_natCast, steps]
          ring
        rw [step, ih, pow_succ, mul_assoc]
    have zero : x 0 = 0 := by
      refine le_antisymm ?_ (Int.fract_nonneg _)
      by_contra! gx
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x 0) bp
      have upper : x n < 1 := Int.fract_lt_one _
      rw [e0, mul_comm] at upper
      exact ((div_lt_iff₀ gx).mp hn).not_ge upper.le
    refine ⟨(⌊(f 0:ℝ)*r⌋ : ℚ) / (f 0:ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff
      (Nat.cast_pos.mpr (pos 0)).ne', mul_comm r (f 0 : ℝ)]
    exact (sub_eq_zero.mp zero).symm
  · rintro ⟨q, rfl⟩
    apply ratio_of_multiple (z := q.num) hb q.den_pos
    rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]

end SpecialNumbers
end
