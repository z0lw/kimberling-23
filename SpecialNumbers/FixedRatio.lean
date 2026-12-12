module

public import SpecialNumbers.Threshold
public import SpecialNumbers.Dimension

/-!
# Sharp transition for each fixed integral ratio

Beyond the threshold (including equality), only rational slopes work.
Below it, digit sets of positive dimension give the fixed ratio locally.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Metric Filter Set
open scoped NNReal ENNReal Topology

namespace Coding

theorem binary_positive {B : ℕ} (h : 2 ≤ B) (hs : (2:ℝ)/B ≤ 1/2) :
    0 < dimH (range (encode h)) := by
  have hb : 0 < B := by omega
  have p : (0:ℝ) < B := by positivity
  let α : ℝ≥0 := ⟨(B:ℝ)⁻¹, by positivity⟩
  have pos : 0 < α := NNReal.coe_pos.mp (by change (0:ℝ) < (B:ℝ)⁻¹; positivity)
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr pos)
    (dim_lower h (by simpa using hs) (by decide) pos ?_)
  have e : (B:ℝ) ≤ (2:ℝ) ^ B := by exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  apply (Real.rpow_le_rpow p.le e (inv_nonneg.mpr p.le)).trans
  rw [Real.pow_rpow_inv_natCast (by norm_num) hb.ne']
  norm_num

/-- Put a free zero or one at each L-th place. Intermediate base-b
shifts stay small too, because there is at most one nonzero digit per block. -/
theorem separated_tails {b L : ℕ} (hb : 1 < b) (hl : 0 < L)
    (h : 2 ≤ b ^ L) (x : ℕ → Fin 2) (n : ℕ) :
    ∃ (v : ℕ) (u : ℝ), 0 ≤ u ∧
      b * u ≤ 1 + (2:ℝ) / (b ^ L : ℕ) ∧
      (b:ℝ)^n * encode h x = (v:ℝ)+u := by
  let m := n / L
  let k := n % L
  have de : n = k + L*m := (Nat.mod_add_div n L).symm
  have kl : k+1 ≤ L := Nat.mod_lt n hl
  obtain ⟨w, eq⟩ := shift h x m
  let y := tail x m
  have pos := nonneg h y
  refine ⟨b^k*w, (b:ℝ)^k * encode h y, mul_nonneg (by positivity) pos, ?_, ?_⟩
  · have ble : (1:ℝ) ≤ b := by exact_mod_cast hb.le
    have one : ((y 0).val:ℝ) ≤ 1 := by exact_mod_cast (show (y 0).val ≤ 1 by omega)
    have eh : ((b^L:ℕ):ℝ) * encode h y ≤ 1 + (2:ℝ) / (b ^ L : ℕ) := by
      rw [one_step]
      exact add_le_add one (by simpa using small h (tail y 1))
    rw [← mul_assoc, ← pow_succ']
    rw [Nat.cast_pow] at eh ⊢
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ble kl) pos).trans eh
  · rw [Nat.cast_pow] at eq
    rw [de, pow_add, pow_mul, mul_assoc, eq, mul_add]
    simp [y]

theorem spaced_ratio {b L d : ℕ} (a : ℤ) (hd : 0 < d) (hb : 1 < b) (hl : 0 < L)
    (h : 2 ≤ b ^ L) (x : ℕ → Fin 2) {t : ℝ} (ht : t = (a - encode h x) / d)
    (outer : 1 < |t⁻¹|) (bound : 1 + (2:ℝ) / (b ^ L : ℕ) < b * |t|) :
    Ratio b t⁻¹ := by
  have bp : 0 < (b:ℝ) := by positivity
  obtain ⟨f, pos, mono, val⟩ := powers_of_tails a hd hb ht outer (fun n => by
    obtain ⟨v, u, hp, l, e⟩ := separated_tails hb hl h x n
    exact ⟨v, u, hp, lt_of_mul_lt_mul_left (l.trans_lt bound) bp.le, e⟩)
  refine ⟨f, pos, mono, fun n => ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_natCast]
  change beatty t⁻¹ (f (n+1)) = (b:ℝ) * beatty t⁻¹ (f n)
  rw [val, val]
  push_cast
  rw [pow_succ]
  ring

end Coding


open Coding

/-- Every such interval contains a full separated two-digit family. -/
theorem fixed_ratio_family {b : ℕ} (hb : 1 < b) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    (upper : ∀ r ∈ U, |r| < (b:ℝ)) :
    ∃ (a : ℤ) (d B : ℕ) (h : 2 ≤ B), 0 < d ∧ (2:ℝ)/B ≤ 1/2 ∧
      ∀ x : ℕ → Fin 2,
        let t := ((a:ℝ) - encode h x)/d
        t ≠ 0 ∧ t⁻¹ ∈ U ∧ Ratio b t⁻¹ := by
  have bp : (1:ℝ) < b := by exact_mod_cast hb
  have bp' : (0:ℝ) < b := by linarith
  have hL (r : ℝ) (hr : r ∈ U) : (b:ℝ)⁻¹ < |r⁻¹| := by
    rw [abs_inv, inv_lt_inv₀ bp' (zero_lt_one.trans (hu r hr))]
    exact upper r hr
  obtain ⟨a, d, δ, hd, hδ, half, loc⟩ := neighborhood_above (b:ℝ)⁻¹ ho hn hu hL
  obtain ⟨L, hpow⟩ := pow_unbounded_of_one_lt (max 2 (2/δ)) bp
  obtain ⟨big, bound⟩ := max_lt_iff.mp hpow
  have hl : 0 < L := by
    by_contra! z
    norm_num [Nat.eq_zero_of_le_zero z] at big
  have le : 2 ≤ b^L := by exact_mod_cast big.le
  have small' : (2:ℝ) / (b^L:ℕ) < δ := by
    rw [Nat.cast_pow, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hδ).mp bound
  refine ⟨a, d, b^L, le, hd, small'.le.trans half, fun x => ?_⟩
  let t := ((a:ℝ) - encode le x) / d
  have ht : t⁻¹ ∈ U ∧ (b:ℝ)⁻¹ + δ < |t| :=
    loc _ (nonneg le x) ((small le x).trans_lt (by simpa using small'))
  have bd : 1 + (2:ℝ) / (b^L:ℕ) < b * |t| := by
    have e := mul_lt_mul_of_pos_left ht.2 bp'
    rw [mul_add, mul_inv_cancel₀ bp'.ne'] at e
    exact (add_lt_add_right (small'.trans_le (le_mul_of_one_le_left hδ.le bp.le)) 1).trans e
  have pt : 0 < |t| := lt_trans (by positivity) ht.2
  exact ⟨abs_pos.mp pt, ht.1, spaced_ratio a hd hb hl le x rfl (hu _ ht.1) bd⟩

theorem fixed_ratio_positive_dimension {b : ℕ} (hb : 1 < b) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    (upper : ∀ r ∈ U, |r| < (b:ℝ)) : 0 < dimH {r ∈ U | Ratio b r} := by
  obtain ⟨a, d, B, h, hd, hs, all⟩ := fixed_ratio_family hb ho hn hu upper
  let V := {r ∈ U | Ratio b r}
  have lip := coordinate_bound a d (V := V) (fun r hr => hu r hr.1)
  refine (binary_positive h hs).trans_le ((dimH_mono ?_).trans lip.dimH_image_le)
  rintro _ ⟨x, rfl⟩
  refine ⟨_, (all x).2, ?_⟩
  simp only [inv_inv]
  rw [mul_div_cancel₀ _ (by positivity), sub_sub_cancel]

theorem fixed_ratio_outer_dimension {b : ℕ} (hb : 1 < b) :
    dimH {r : ℝ | (b:ℝ) ≤ |r| ∧ Ratio b r} = 0 := by
  apply Set.Countable.dimH_zero
  refine (Set.countable_range (fun q : ℚ => (q:ℝ))).mono ?_
  exact fun _ h => (fixed_ratio_iff_rational hb h.1).mp h.2

end SpecialNumbers
end
