module

public import SpecialNumbers.Geometric

/-!
# Local Hausdorff dimension

Every nonempty open subset of the outer region contains a set of
Hausdorff dimension one admitting geometric subsequences, and so
the same holds for the full set of special numbers.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Metric Filter Set
open scoped NNReal ENNReal Topology

namespace Coding

theorem neighborhood_above {U : Set ℝ} (l : ℝ) (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) (hL : ∀ r ∈ U, l < |r⁻¹|) :
    ∃ (a : ℤ) (d : ℕ) (δ : ℝ), 0 < d ∧ 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ x : ℝ, 0 ≤ x → x < δ → (((a:ℝ) - x) / d)⁻¹ ∈ U ∧
        l + δ < |((a:ℝ) - x) / d| := by
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho hn
  let p := q⁻¹
  have mem : ((p:ℝ)⁻¹) ∈ U := by simpa [p] using hq
  let f (x : ℝ) := ((p.num:ℝ) - x) / p.den
  have fe : f 0 = p := by simp [f, Rat.cast_def]
  have fm : (f 0)⁻¹ ∈ U := fe.symm ▸ mem
  have fne : f 0 ≠ 0 := by
    intro e
    have lt := hu _ fm
    norm_num [e] at lt
  have c : ContinuousAt f 0 :=
    (continuousAt_const.sub continuousAt_id).div_const _
  have inU : ∀ᶠ x in 𝓝 (0:ℝ), (f x)⁻¹ ∈ U :=
    (c.inv₀ fne).preimage_mem_nhds (ho.mem_nhds fm)
  have fp : 0 < |f 0| - l := sub_pos.mpr (by simpa only [inv_inv] using hL _ fm)
  have lb : ∀ᶠ x in 𝓝 (0:ℝ), l + (|f 0| - l)/2 < |f x| :=
    continuousAt_const.eventually_lt c.abs (by linarith)
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp (inU.and lb)
  let δ := min ε (min (1/2) ((|f 0|-l)/2))
  refine ⟨p.num, p.den, δ, p.den_pos, lt_min he (lt_min (by norm_num) (half_pos fp)),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro x nx hx
  have hit := hε (y := x) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nx]
    exact hx.trans_le (min_le_left _ _))
  exact ⟨hit.1, lt_of_le_of_lt (add_le_add le_rfl
    ((min_le_right _ _).trans (min_le_right _ _))) hit.2⟩

theorem coordinate_bound (a : ℤ) (d : ℕ) {V : Set ℝ} (h : ∀ r ∈ V, 1 < |r|) :
    LipschitzOnWith d (fun r : ℝ => (a:ℝ) - d * r⁻¹) V := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have nx := abs_pos.mp (zero_lt_one.trans (h x hx))
  have ny := abs_pos.mp (zero_lt_one.trans (h y hy))
  have e : (a:ℝ) - d * x⁻¹ - ((a:ℝ) - d * y⁻¹) = (d:ℝ) * (y⁻¹ - x⁻¹) := by ring
  rw [NNReal.coe_natCast, Real.dist_eq, Real.dist_eq, e, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg d), inv_sub_inv ny nx, abs_div, abs_mul]
  exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (h y hy).le (h x hx).le)) (by positivity)

end Coding

open Coding

theorem geometric_dimension {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) : dimH {r ∈ U | Geometric r} = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  obtain ⟨a, d, δ, hd, hδ, hhalf, loc⟩ := neighborhood_above 0 ho hn hu
    (fun r hr => abs_pos.mpr (inv_ne_zero (abs_pos.mp (zero_lt_one.trans (hu r hr)))))
  simp only [zero_add] at loc
  let V := {r ∈ U | Geometric r}
  have lip := coordinate_bound a d (V := V) (fun r hr => hu r hr.1)
  apply ENNReal.le_of_forall_nnreal_lt
  intro α ha
  rcases eq_or_lt_of_le (show 0 ≤ α from bot_le) with e | pos
  · simp [← e]
  have lt : (α:ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp ha)
  obtain ⟨m, b, hm, h, sm, pw⟩ := choose_bases hδ lt
  refine (dim_lower h (sm.le.trans hhalf) hm pos pw).trans
    ((dimH_mono ?_).trans lip.dimH_image_le)
  rintro _ ⟨x, rfl⟩
  let t := ((a:ℝ) - encode h x) / d
  have ht : t⁻¹ ∈ U ∧ δ < |t| := loc _ (nonneg h x) ((small h x).trans_lt sm)
  refine ⟨t⁻¹, ⟨ht.1, yields_geometric a h hd (hm.trans_le h) x rfl
    (sm.trans ht.2) (hu _ ht.1)⟩, ?_⟩
  simp only [inv_inv]
  dsimp [t]
  rw [mul_div_cancel₀ _ (by positivity), sub_sub_cancel]

theorem special_dimension {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) : dimH {r ∈ U | Special r} = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  rw [← geometric_dimension ho hn hu]
  exact dimH_mono (fun _ hr => ⟨hr.1, hr.2.special⟩)

end SpecialNumbers
end
