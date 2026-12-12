module

public import SpecialNumbers.Digits

/-!
# The floor-sequence characterization

We start the original sequence at m=1. A subsequence is infinite and has
strictly increasing positive indices. Its values need not be distinct.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Finset

def beatty (r : ℝ) (m : ℕ) : ℝ := (⌊(m : ℝ) * r⌋ : ℝ)

/-- Kimberling's property. Only the values must satisfy a homogeneous linear
    recurrence. No recurrence is imposed on the indices. -/
def Special (r : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧ Recurrent (fun i => beatty r (f i))

/-- An integer multiple gives a homogeneous progression, including r = 0. -/
theorem integer_multiple {r : ℝ} {m : ℕ} {z : ℤ} (hm : 0 < m)
    (he : (m : ℝ) * r = z) : Special r := by
  let f := fun i : ℕ => (i+1)*m
  refine ⟨f, fun i => Nat.mul_pos (by omega) hm,
    fun i j hij => Nat.mul_lt_mul_of_pos_right (by omega) hm, ?_⟩
  have eq : (fun i => beatty r (f i)) = fun i : ℕ => (z : ℝ) * i + z := by
    funext i
    have e : (f i : ℝ) * r = (((i : ℤ) + 1) * z : ℤ) := by
      simp only [f, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.cast_mul, Int.cast_add,
        Int.cast_natCast, Int.cast_one, mul_assoc, he]
    rw [beatty, e, Int.floor_intCast]
    push_cast
    ring
  rw [eq]
  exact recurrent_progression _ _

theorem small_special {r : ℝ} (hs : |r| ≤ 1) : Special r := by
  obtain ⟨l, u⟩ := abs_le.mp hs
  rcases lt_trichotomy r 0 with hr | hr | hr
  · let f := fun i : ℕ => ⌊((i : ℝ)+1) / (-r)⌋₊
    have hn : 0 < -r := by linarith
    have val : ∀ i : ℕ, (f i : ℝ) * (-r) ≤ i+1 ∧ (i : ℝ) < f i * (-r) := by
      intro i
      have h1 : (f i : ℝ) ≤ ((i : ℝ)+1) / (-r) := Nat.floor_le (by positivity)
      have h2 : ((i : ℝ)+1)/(-r) < (f i : ℝ)+1 := Nat.lt_floor_add_one _
      exact ⟨(le_div_iff₀ hn).mp h1, by linarith [(div_lt_iff₀ hn).mp h2]⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      by_contra! hi
      have e := (val i).2
      rw [Nat.eq_zero_of_le_zero hi, Nat.cast_zero, zero_mul] at e
      exact (Nat.cast_nonneg i).not_gt e
    · apply strictMono_nat_of_lt_succ
      intro i
      have cmp := (val (i+1)).2
      rw [Nat.cast_add, Nat.cast_one] at cmp
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right ((val i).1.trans_lt cmp) hn.le)
    · have eq : (fun i => beatty r (f i)) = fun i : ℕ => (-1 : ℝ)*i + (-1) := by
        funext i
        have he : ⌊(f i : ℝ) * r⌋ = -(i : ℤ) - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith [(val i).1, (val i).2]
        rw [beatty, he]
        push_cast
        ring
      rw [eq]
      exact recurrent_progression _ _
  · exact integer_multiple (m := 1) (z := 0) (by decide) (by simp [hr])
  · let f := fun i : ℕ => ⌈((i : ℝ)+1) / r⌉₊
    have val : ∀ i : ℕ, (i : ℝ) + 1 ≤ f i * r ∧ (f i : ℝ) * r < i + 1 + 1 := by
      intro i
      have h1 : ((i : ℝ)+1)/r ≤ (f i : ℝ) := Nat.le_ceil _
      have h2 : (f i : ℝ) < ((i : ℝ)+1)/r + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 := (lt_div_iff₀ hr).mp (show (f i : ℝ)-1 < ((i : ℝ)+1)/r by linarith)
      exact ⟨(div_le_iff₀ hr).mp h1, by linarith⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      by_contra! hi
      have e := (val i).1
      rw [Nat.eq_zero_of_le_zero hi, Nat.cast_zero, zero_mul] at e
      linarith [Nat.cast_nonneg (α := ℝ) i]
    · apply strictMono_nat_of_lt_succ
      intro i
      have cmp := (val (i+1)).1
      rw [Nat.cast_add, Nat.cast_one] at cmp
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right ((val i).2.trans_le cmp) hr.le)
    · have eq : (fun i => beatty r (f i)) = fun i : ℕ => (1 : ℝ)*i + 1 := by
        funext i
        have he : ⌊(f i : ℝ) * r⌋ = (i : ℤ)+1 := by
          rw [Int.floor_eq_iff]
          push_cast
          exact val i
        rw [beatty, he]
        push_cast
        ring
      rw [eq]
      exact recurrent_progression _ _

def magnitude (r : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ)*r⌋.natAbs

def direction (r : ℝ) : ℝ := if r < 0 then -1 else 1

theorem magnitude_eq (r : ℝ) (m : ℕ) :
    (magnitude r m : ℝ) = direction r * beatty r m := by
  have h : (magnitude r m : ℝ) = |beatty r m| := by
    unfold magnitude beatty
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h]
  by_cases hr : r < 0
  · have neg : beatty r m ≤ 0 := Int.cast_nonpos.mpr
      (Int.floor_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr.le))
    simp [direction, hr, abs_of_nonpos neg]
  · have pos : 0 ≤ beatty r m := Int.cast_nonneg
      (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (le_of_not_gt hr)))
    simp [direction, hr, abs_of_nonneg pos]

theorem mag_bounds (r : ℝ) (m : ℕ) :
    (magnitude r m : ℝ) ≤ (m : ℝ) * |r| + shift r ∧
    (m : ℝ) * |r| + shift r ≤ (magnitude r m : ℝ) + 1 := by
  rw [magnitude_eq]
  have h1 : beatty r m ≤ (m : ℝ)*r := Int.floor_le _
  have h2 : (m : ℝ)*r < beatty r m + 1 := Int.lt_floor_add_one _
  by_cases hr : r < 0
  · rw [abs_of_neg hr]
    simp only [shift, direction, ite_eq_left hr]
    constructor <;> linarith
  · rw [abs_of_nonneg (le_of_not_gt hr)]
    simp only [shift, direction, ite_eq_right hr]
    constructor <;> linarith

theorem mag_strict {r : ℝ} (hr : 1 < |r|) : StrictMono (magnitude r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have next := (mag_bounds r (i+1)).2
  rw [Nat.cast_add, Nat.cast_one] at next
  exact Nat.cast_lt.mp (show (magnitude r i : ℝ) < magnitude r (i+1) by
    linarith [(mag_bounds r i).1])

theorem small_survives {r : ℝ} (hs : |r| ≤ 1) : Survives r := by
  apply (survives_iff r).mpr
  refine ⟨fun i => i+1, fun i => Nat.succ_pos i, fun i j hij => Nat.succ_lt_succ hij, fun _ => Or.inl hs, ?_⟩
  simpa using recurrent_progression 1 1

theorem Special.survives {r : ℝ} (h : Special r) : Survives r := by
  by_cases hs : |r| ≤ 1
  · exact small_survives hs
  obtain ⟨f, hf, mf, rec⟩ := h
  have mono := mag_strict (lt_of_not_ge hs)
  refine (survives_iff r).mpr ⟨magnitude r ∘ f, fun i => (hf i).trans_le (mono.id_le (f i)),
    mono.comp mf, fun i => Or.inr ⟨f i, mem_Icc.mpr ⟨hf i, mono.id_le (f i)⟩,
      mag_bounds r (f i)⟩, ?_⟩
  simpa only [Function.comp_apply, magnitude_eq] using rec.smul (direction r)

/-- If a closed endpoint is spurious then a positive multiple of the slope
    is integral, which already gives a solution. -/
theorem realize_window {r : ℝ} {q : ℕ} (h : Window r q)
    (hn : ∀ m : ℕ, 0 < m → ∀ z : ℤ, (m:ℝ) * r ≠ z) :
    ∃ m : ℕ, 0 < m ∧ beatty r m = direction r * q := by
  obtain ⟨m, hm, low, high⟩ := h
  have pos : 0 < m := (mem_Icc.mp hm).1
  refine ⟨m, pos, ?_⟩
  by_cases hr : r < 0
  · simp only [abs_of_neg hr, shift, ite_eq_left hr] at low high
    have strict : (m : ℝ)*r < -(q : ℝ) + 1 := by
      by_contra! e
      exact hn m pos (-(q:ℤ)+1) (by push_cast; linarith)
    have he : ⌊(m : ℝ) * r⌋ = -(q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, strict⟩
    simp [beatty, he, direction, hr]
  · simp only [abs_of_nonneg (le_of_not_gt hr), shift, ite_eq_right hr] at low high
    have strict : (m : ℝ)*r < q + 1 := by
      by_contra! e
      exact hn m pos ((q:ℤ)+1) (by push_cast; linarith)
    have he : ⌊(m : ℝ) * r⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, strict⟩
    simp [beatty, he, direction, hr]

theorem Survives.special {r : ℝ} (h : Survives r) : Special r := by
  by_cases hs : |r| ≤ 1
  · exact small_special hs
  by_contra hn
  obtain ⟨q, _, mq, hw, rec⟩ := (survives_iff r).mp h
  choose f hf he using fun i => realize_window ((hw i).resolve_left hs)
    (fun _ hm _ he => hn (integer_multiple hm he))
  have mag : ∀ i, magnitude r (f i) = q i := by
    intro i
    apply Nat.cast_injective (R := ℝ)
    rw [magnitude_eq, he]
    unfold direction
    split <;> ring
  apply hn
  refine ⟨f, hf, ?_, ?_⟩
  · intro i j hij
    apply (mag_strict (lt_of_not_ge hs)).lt_iff_lt.mp
    rw [mag, mag]
    exact mq hij
  · simp_rw [he]
    exact rec.smul _

/-- Main theorem. No recurrence coefficients or infinite sequences of
    indices are inputs to the right-hand side. -/
theorem characterization (r : ℝ) :
    Special r ↔ ∃ B d : ℕ, ∀ n : ℕ, Accepts (DigitMask r) B d n :=
  ⟨Special.survives, Survives.special⟩

end SpecialNumbers
