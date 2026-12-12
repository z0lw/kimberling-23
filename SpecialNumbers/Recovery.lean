module

public import SpecialNumbers.Endpoints

/-!
# Recovering actual indices from the limiting code

For magnitude greater than one there is only one multiple in a given
closed cell. Nearest-integer rounding recovers its multiplier. Taking
alternate cells guarantees strictly increasing indices even at ties
between adjacent cells.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Codes
open Finset

def nearest (r : ℝ) (q : ℕ) : ℕ :=
  ⌊((q : ℝ) + 1/2 - shift r) / |r| + 1/2⌋₊

def signed (r : ℝ) (q : ℕ) : ℤ := if r < 0 then -(q : ℤ) else (q : ℤ)

def indices (r : ℝ) (j i : ℕ) := nearest r (word j (2*i))

theorem nearest_spec {r : ℝ} {q : ℕ} (hr : 1 < |r|) (h : Window r q) :
    0 < nearest r q ∧ (q : ℝ) ≤ nearest r q * |r| + shift r ∧
      (nearest r q : ℝ) * |r| + shift r ≤ (q : ℝ) + 1 := by
  obtain ⟨m, hm, low, high⟩ := h
  have pos : 0 < m := (mem_Icc.mp hm).1
  have hs : 0 < |r| := by linarith
  have eq : nearest r q = m := by
    rw [nearest, Nat.floor_eq_iff' pos.ne']
    have h₁ : (m : ℝ)-1/2 ≤ ((q : ℝ)+1/2-shift r)/|r| :=
      (le_div_iff₀ hs).mpr (by linarith)
    have h₂ : ((q : ℝ)+1/2-shift r)/|r| < (m : ℝ)+1/2 :=
      (div_lt_iff₀ hs).mpr (by linarith)
    constructor <;> linarith
  exact eq.symm ▸ (show 0 < m ∧ (q : ℝ) ≤ m * |r| + shift r ∧
    (m : ℝ) * |r| + shift r ≤ (q : ℝ) + 1 from ⟨pos, low, high⟩)

theorem recover_indices {r : ℝ} {j : ℕ} (hr : 1 < |r|) (h : Works r j) :
    (∀ i, 0 < indices r j i) ∧ StrictMono (indices r j) ∧
      Recurrent (fun i => beatty r (indices r j i)) := by
  obtain ⟨_, mono, hits, rec⟩ := decoded h
  let f (i) := nearest r (word j i)
  let z (i) := signed r (word j i)
  have spec (i) := nearest_spec hr ((hits i).resolve_left hr.not_ge)
  have pos (i) : 0 < f i := (spec i).1
  have bounds (i) : (z i : ℝ) ≤ f i * r ∧ (f i : ℝ) * r ≤ z i + 1 := by
    obtain ⟨_, l, u⟩ := spec i
    by_cases neg : r < 0
    · simp only [shift, abs_of_neg neg, ite_eq_left neg] at l u
      simp only [z, signed, ite_eq_left neg, Int.cast_neg, Int.cast_natCast, f]
      constructor <;> linarith
    · simp only [shift, abs_of_nonneg (not_lt.mp neg), ite_eq_right neg] at l u
      simp only [z, signed, ite_eq_right neg, Int.cast_natCast, f]
      constructor <;> linarith
  have recZ : Recurrent (fun i => (z i : ℝ)) := by
    have eq : (fun i => (z i : ℝ)) = fun i => direction r * (word j i : ℝ) := by
      funext i
      by_cases h : r < 0 <;> simp [z, signed, direction, h]
    rw [eq]
    exact rec.smul _
  refine ⟨fun i => pos _, ?_, floor_recurrence hr pos bounds recZ 2⟩
  intro i k lt
  have step : word j (2*i) + 1 < word j (2*k) :=
    lt_of_le_of_lt (mono (show 2*i < 2*i+1 by omega)) (mono (by omega))
  have gap : (word j (2*i) : ℝ) + 1 < word j (2*k) := by exact_mod_cast step
  have cmp : (f (2*i) : ℝ) * |r| < f (2*k) * |r| := by
    dsimp only [f]
    linarith [(spec (2*i)).2.2, (spec (2*k)).2.1]
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right cmp (abs_nonneg r))

/-- The same code eventually returned by firstCode specifies actual
indices, including for rational r and for negative r. -/
theorem learn_indices {r : ℝ} (hr : 1 < |r|) (h : Special r) :
    ∃ j, (∃ m, ∀ n ≥ m, selected r n = j) ∧
      (∀ i, 0 < indices r j i) ∧ StrictMono (indices r j) ∧
      Recurrent (fun i => beatty r (indices r j i)) := by
  obtain ⟨j, works, _, stable⟩ := recover_least h
  exact ⟨j, stable, recover_indices hr works⟩

end SpecialNumbers.Codes
end
