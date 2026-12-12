module

public import SpecialNumbers.Closed
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Holes next to an admissible multiplier

At any slope of magnitude greater than one, every exact window creates
a gap immediately beyond it. This works for either sign and for any
unbounded increasing sequence, independently of linear recurrence.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Metric Filter MeasureTheory
open scoped Topology

private theorem reflected_center {r z d : ℝ} (hz : |r| < z-d) (hp : 0 < d)
    (hr : 1 < |r|) :
    dist r (direction r * z) = z - |r| ∧
    ∀ y ∈ closedBall (direction r * z) d,
      shift y = shift r ∧ z-d ≤ |y| ∧ |y| ≤ z+d := by
  rw [Real.dist_eq]
  by_cases h : r < 0
  · rw [abs_of_neg h] at hz hr ⊢
    rw [direction, ite_eq_left h, neg_one_mul]
    refine ⟨by rw [abs_of_pos (by linarith)]; ring, ?_⟩
    intro y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    have hn : y < 0 := by linarith
    rw [shift, shift, ite_eq_left hn, ite_eq_left h, abs_of_neg hn]
    exact ⟨rfl, by linarith, by linarith⟩
  · rw [abs_of_nonneg (not_lt.mp h)] at hz hr ⊢
    rw [direction, ite_eq_right h, one_mul]
    refine ⟨by rw [abs_of_neg (by linarith)]; ring, ?_⟩
    intro y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    have hn : 0 ≤ y := by linarith
    rw [shift, shift, ite_eq_right (not_lt.mpr hn), ite_eq_right h, abs_of_nonneg hn]
    exact ⟨rfl, by linarith, by linarith⟩

private theorem gap {q m : ℕ} {r ε K : ℝ} (hp : 0 < ε) (hs : 1+4*ε = |r|)
    (hK : 1+2*ε ≤ K*ε) (hm : 0 < (m : ℝ))
    (lo : (q : ℝ) ≤ m*|r|+shift r) (hi : (m : ℝ)*|r|+shift r ≤ q+1) :
    ∃ z : ℝ, r ∈ closedBall z (K*(ε/m)) ∧
      ∀ y ∈ closedBall z (ε/m), y ∉ letter q := by
  let z := ((q : ℝ)+1+2*ε-shift r)/m
  let d := ε/m
  have ez : (m : ℝ)*z = q+1+2*ε-shift r := mul_div_cancel₀ _ hm.ne'
  have ed : (m : ℝ)*d = ε := mul_div_cancel₀ _ hm.ne'
  have near : |r| < z-d := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith
  have far : z-|r| ≤ K*d := by
    apply le_of_mul_le_mul_left _ hm
    have he : (m : ℝ)*(K*d) = K*ε := by rw [mul_left_comm, ed]
    linarith
  obtain ⟨center, bounds⟩ := reflected_center near (div_pos hp hm) (by linarith)
  refine ⟨direction r*z, mem_closedBall.mpr (center.trans_le far), ?_⟩
  intro y hy
  obtain ⟨sign, l, u⟩ := bounds y hy
  have large : 1 + 4*ε < |y| := by linarith
  have lower : (q : ℝ)+1 < m*|y|+shift y := by
    linarith only [sign, mul_le_mul_of_nonneg_left l hm.le, ez, ed, hp]
  have upper : ((m : ℝ)-1)*|y|+shift y < q := by
    linarith only [sign, mul_le_mul_of_nonneg_left u hm.le, ez, ed, large, hp]
  rintro (small | ⟨k, _, kl, ku⟩)
  · linarith
  by_cases e : m ≤ k
  · have le : (m : ℝ) ≤ k := by exact_mod_cast e
    linarith only [ku, lower, mul_le_mul_of_nonneg_right le (abs_nonneg y)]
  · have le : (k : ℝ) ≤ m-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show k+1 ≤ m by omega)
    linarith only [kl, upper, mul_le_mul_of_nonneg_right le (abs_nonneg y)]

theorem nearby_holes {q : ℕ → ℕ} (hq : StrictMono q)
    {r : ℝ} (hr : 1 < |r|) (hx : r ∈ piece q) :
    ∃ (K : ℕ) (z δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) ∧
      (∀ i, r ∈ closedBall (z i) (K * δ i)) ∧
      (∀ i, piece q ∩ closedBall (z i) (δ i) = ∅) := by
  let ε := (|r|-1)/4
  have hp : 0 < ε := by unfold ε; linarith
  have hs : 1 + 4*ε = |r| := by unfold ε; ring
  obtain ⟨K, hk⟩ := exists_nat_gt ((1+2*ε)/ε)
  have hK := ((div_lt_iff₀ hp).mp hk).le
  choose m hm hlo hhi using fun i => (member_piece.mp hx i).resolve_left (not_le.mpr hr)
  have hm' (i : ℕ) : 0 < (m i : ℝ) := by
    exact_mod_cast (show 0 < m i from (Finset.mem_Icc.mp (hm i)).1)
  choose z hz hy using fun i => gap hp hs hK (hm' i) (hlo i) (hhi i)
  have tq : Tendsto (fun i => (q i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq.tendsto_atTop
  have tm : Tendsto (fun i => (m i : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr (fun B => ?_)
    filter_upwards [tq.eventually (eventually_ge_atTop (B*|r|+shift r))] with i hi
    apply le_of_mul_le_mul_right _ (by linarith : 0 < |r|)
    linarith only [hlo i, hi]
  refine ⟨K, z, fun i => ε / m i, ?_, hz, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tm,
      Eventually.of_forall fun i => div_pos hp (hm' i)⟩
  · intro i
    exact eq_empty_of_forall_notMem (fun y h => hy i y h.2 (mem_iInter.mp h.1 i))

end SpecialNumbers
end
