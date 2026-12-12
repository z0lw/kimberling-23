module

public import SpecialNumbers.Beatty
public import SpecialNumbers.Coding

/-!
# Geometric subsequences from a small-tail expansion

For t = 1/r = (a−x)/d with a an integer and d positive, suppose that
every base-b tail of x lies in [0, |t|). Then the values include
sign(r) d b^n. The construction works at terminating expansions too.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Metric Filter
open scoped NNReal ENNReal Topology

def Geometric (r : ℝ) : Prop :=
  ∃ d b : ℕ, 0 < d ∧ 1 < b ∧ ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
    ∀ n, beatty r (f n) = direction r * ((d * b ^ n : ℕ) : ℝ)

theorem Geometric.special {r : ℝ} (hg : Geometric r) : Special r := by
  obtain ⟨d, b, _, _, f, pos, mono, val⟩ := hg
  refine ⟨f, pos, mono, ⟨1, fun _ => (b:ℝ)⟩, ?_⟩
  intro i
  change beatty r (f (i+1)) = ∑ j : Fin 1, (b:ℝ) * beatty r (f (i+j.val))
  simp [val, pow_succ]
  ring

namespace Coding

theorem signed_floor {t : ℝ} {z : ℤ} {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 0 ≤ u) (lt : u < |t|) (hz : (z:ℝ) = q * t + u) :
    ∃ j : ℕ, 0 < j ∧ beatty t⁻¹ j = direction t⁻¹ * q := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ne : t ≠ 0 := abs_pos.mp (hu.trans_lt lt)
  have e : (z:ℝ) * t⁻¹ = q + u * t⁻¹ := by
    rw [hz, add_mul, mul_assoc, mul_inv_cancel₀ ne, mul_one]
  have za : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rcases ne.lt_or_gt with neg | pos
  · rw [abs_of_neg neg] at lt
    have rt : t⁻¹ < 0 := inv_lt_zero.mpr neg
    have loss : -1 < u * t⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff_of_neg neg]
      linarith
    have gain := mul_nonpos_of_nonneg_of_nonpos hu rt.le
    have zn : (z:ℝ) < 0 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos h rt.le]
    rw [abs_of_neg zn] at za
    have fl : ⌊(z.natAbs:ℝ) * t⁻¹⌋ = -(q:ℤ) := by
      rw [Int.floor_eq_iff, za, neg_mul, e]
      push_cast
      constructor <;> linarith
    exact ⟨z.natAbs, Nat.cast_pos (α := ℝ) |>.mp (by linarith), by
      rw [beatty, fl]; simp [direction, rt]⟩
  · rw [abs_of_pos pos] at lt
    have rt : 0 < t⁻¹ := inv_pos.mpr pos
    have gain : u * t⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ pos]
      linarith
    have loss := mul_nonneg hu rt.le
    have zp : (0:ℝ) < z := by rw [hz]; positivity
    rw [abs_of_pos zp] at za
    have fl : ⌊(z.natAbs:ℝ) * t⁻¹⌋ = (q:ℤ) := by
      rw [Int.floor_eq_iff, za, e]
      push_cast
      constructor <;> linarith
    exact ⟨z.natAbs, Nat.cast_pos (α := ℝ) |>.mp (by linarith), by
      rw [beatty, fl]; simp [direction, not_lt.mpr rt.le]⟩

theorem powers_of_tails {b d : ℕ} (a : ℤ) (hd : 0 < d) (hb : 1 < b)
    {X t : ℝ} (ht : t = (a - X) / d) (outer : 1 < |t⁻¹|)
    (tails : ∀ n : ℕ, ∃ (v : ℕ) (u : ℝ), 0 ≤ u ∧ u < |t| ∧ (b:ℝ)^n * X = (v:ℝ)+u) :
    ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∀ n, beatty t⁻¹ (f n) = direction t⁻¹ * ((d * b ^ n : ℕ) : ℝ) := by
  let q := fun i : ℕ => d * b ^ i
  have value (n : ℕ) :
      ∃ j : ℕ, 0 < j ∧ beatty t⁻¹ j = direction t⁻¹ * (q n : ℝ) := by
    obtain ⟨v, u, pos, lt, ev⟩ := tails n
    refine signed_floor (z := a * (b:ℤ)^n - v) (by unfold q; positivity)
      pos lt ?_
    dsimp [q]
    push_cast
    have re : (d:ℝ) * t = a - X := by
      rw [ht, mul_div_cancel₀ _ (by positivity)]
    linear_combination ev - (b:ℝ) ^ n * re
  choose f pos eq using value
  have mag (n) : magnitude t⁻¹ (f n) = q n := by
    apply Nat.cast_injective (R := ℝ)
    rw [magnitude_eq, eq]
    unfold direction
    split <;> ring
  refine ⟨f, pos, ?_, eq⟩
  intro i j lt
  apply (mag_strict outer).lt_iff_lt.mp
  rw [mag, mag]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb lt) hd

theorem yields_geometric {m b d : ℕ} (a : ℤ) (h : m ≤ b) (hd : 0 < d)
    (hb : 1 < b) (x : ℕ → Fin m) {t : ℝ} (ht : t = (a - encode h x) / d)
    (small_tail : (m:ℝ)/b < |t|) (outer : 1 < |t⁻¹|) : Geometric t⁻¹ := by
  refine ⟨d, b, hd, hb, powers_of_tails a hd hb ht outer ?_⟩
  intro n
  obtain ⟨v, ev⟩ := shift h x n
  exact ⟨v, _, nonneg h (tail x n), (small h _).trans_lt small_tail, ev⟩

end Coding
end SpecialNumbers
end
