module

public import SpecialNumbers.Holes

/-!
# Density, Lebesgue measure, and Baire category

The off-centre form of the Lebesgue density theorem applies to the sequence
of holes constructed in Holes.lean. This proof does not need Weyl's theorem
or estimates on the growth of a linear recurrence.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

/-- The endpoints are retained so that these outer pieces are closed. -/
def outside (q : ℕ → ℕ) := piece q ∩ {x : ℝ | 1 ≤ |x|}

theorem closed_outside (q : ℕ → ℕ) : IsClosed (outside q) :=
  (piece_closed q).inter (isClosed_le continuous_const continuous_abs)

theorem outside_null {q : ℕ → ℕ} (hq : StrictMono q) : volume (outside q) = 0 := by
  have dens : ∀ᵐ r : ℝ ∂volume, ∀ K : ℕ, r ∈ piece q →
      ∀ z δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) →
        (∀ᶠ n in atTop, r ∈ closedBall (z n) (K * δ n)) →
        Tendsto (fun n => volume (piece q ∩ closedBall (z n) (δ n)) /
          volume (closedBall (z n) (δ n))) atTop (𝓝 1) := by
    apply ae_all_iff.mpr
    intro K
    apply (ae_restrict_iff' (piece_closed q).measurableSet).mp
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0}
      volume (piece q) K] with x hx
    exact fun z δ ht hh => hx z δ ht hh
  have ne : ∀ᵐ r : ℝ ∂volume, r ∉ ({(1:ℝ)} ∪ {-1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_union_null (measure_singleton _) (measure_singleton _))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [dens, ne] with r hr hne
  rintro ⟨hp, hs⟩
  have gt : 1 < |r| := by
    apply lt_of_le_of_ne hs
    intro he
    exact hne ((abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp he.symm)
  obtain ⟨K, z, δ, ht, hh, empty⟩ := nearby_holes hq gt hp
  have bad := hr K hp z δ ht (Eventually.of_forall hh)
  simp only [empty, measure_empty, ENNReal.zero_div] at bad
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds bad)

theorem nowhere_dense_outside {q : ℕ → ℕ} (hq : StrictMono q) :
    IsNowhereDense (outside q) := by
  rw [IsNowhereDense, (closed_outside q).closure_eq]
  by_contra hne
  have pos := isOpen_interior.measure_pos volume (nonempty_iff_ne_empty.mpr hne)
  exact pos.ne' (measure_mono_null interior_subset (outside_null hq))

theorem special_outside_null : volume {r : ℝ | Special r ∧ 1 ≤ |r|} = 0 := by
  let : Countable words := words_countable.to_subtype
  rw [ofPred_and, special_union, iUnion_inter]
  exact measure_iUnion_null fun q => outside_null q.property.2.1

theorem special_outside_meagre : IsMeagre {r : ℝ | Special r ∧ 1 ≤ |r|} := by
  let : Countable words := words_countable.to_subtype
  rw [ofPred_and, special_union, iUnion_inter]
  exact isMeagre_iUnion fun q => (nowhere_dense_outside q.property.2.1).isMeagre

theorem special_volume : volume {r : ℝ | Special r} = 2 := by
  have ae : {r : ℝ | Special r} =ᵐ[volume] Icc (-1) 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp special_outside_null] with r h
    constructor
    · intro hs
      exact abs_le.mp (le_of_not_gt (fun hg => h ⟨hs, hg.le⟩))
    · intro hi
      exact small_special (abs_le.mpr hi)
  rw [measure_congr ae, Real.volume_Icc]
  norm_num

theorem special_dense : Dense {r : ℝ | Special r} := by
  have hr : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  apply hr.mono
  rintro _ ⟨q, rfl⟩
  apply integer_multiple (z := q.num) q.den_pos
  change (q.den : ℝ) * (q : ℝ) = q.num
  rw [Rat.cast_def, mul_comm, div_mul_cancel₀ _ (Nat.cast_pos.mpr q.den_pos).ne']

end SpecialNumbers
end
