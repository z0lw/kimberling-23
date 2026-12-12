module

public import SpecialNumbers.Decisions
public import SpecialNumbers.Bounded

/-!
# Exact orders are complete for differences of two F-sigma sets

The reduction is continuous in the input. It controls the unrestricted
problem, the k-th layer and an order-one witness at one fixed ratio.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Streams Filter Layers
open scoped Topology

namespace Layers.Driver
variable {k : ℕ} {U : Set ℝ} {g : Scene k U} (D : Driver g)

theorem limit_continuous {x y : Bits → Bits} (cx : Continuous x) (cy : Continuous y)
    {t : Bits → ℝ} (hit : ∀ z i, t z ∈ g.body (D.path (x z) (y z) i)) : Continuous t := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := (g.large.eventually (eventually_gt_atTop (1/ε))).exists
  have sameX := (cx.tendsto z).eventually (prefix_nhds (x z) n)
  have sameY := (cy.tendsto z).eventually (prefix_nhds (y z) n)
  filter_upwards [sameX,sameY] with z' hx hy
  let P := D.path (x z) (y z) n
  have h := hit z' n
  rw [D.same hx hy] at h
  have big : 1/ε < g.s P.level :=
    hn.trans_le (g.inc.monotone ((D.inc (x z) (y z)).id_le n))
  have span : g.hi P.level P.tag - g.lo P.level P.tag < ε := by
    apply lt_of_mul_lt_mul_left _ (g.sp P.level).le
    rw [g.length_eq]
    exact g.w1.trans ((div_lt_iff₀ he).mp big)
  have a : t z' ∈ g.cell P.level P.tag := h
  have b : t z ∈ g.cell P.level P.tag := hit z n
  rw [Real.dist_eq, _root_.abs_lt]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

include D in
theorem reduce (hk : 1 < k) {x y : Bits → Bits} (cx : Continuous x) (cy : Continuous y) :
    ∃ f : Bits → ℝ, Continuous f ∧ (∀ z, f z ∈ U) ∧
      ∀ z, (Special (f z) ↔ FiniteOnes (x z)) ∧
        (AtMost k (f z) ↔ FiniteOnes (x z)) ∧
        (ExactOrder k (f z) ↔ FiniteOnes (x z) ∧ ¬ FiniteOnes (y z)) ∧
        (Ratio g.B (f z) ↔ FiniteOnes (x z) ∧ FiniteOnes (y z)) := by
  choose t hit using fun z => D.limit (x z) (y z)
  have ct := D.limit_continuous cx cy hit
  have ne (z) : -t z ≠ 0 := neg_ne_zero.mpr (_root_.abs_pos.mp (g.abs_pos (hit z 0)))
  refine ⟨fun z => slope (t z), ct.neg.inv₀ ne, fun z => g.mem (hit z 0), fun z => ?_⟩
  have h1 := D.inside_upper (x z) (y z) (hit z)
  have h2 : Special (slope (t z)) → FiniteOnes (x z) := fun h =>
    Classical.byContradiction fun no => D.outside_all (x z) (y z) (hit z) no h
  have h3 := D.outside_lower (x z) (y z) (hit z)
  have h4 := D.geometric_tail (x z) (y z) (hit z)
  have low : Ratio g.B (slope (t z)) → AtMost (k-1) (slope (t z)) :=
    fun h => h.atMost (by omega)
  exact ⟨⟨h2,fun h => (h1 h).special⟩, ⟨fun h => h2 h.special, h1⟩,
    ⟨fun h => ⟨h2 h.1.special,fun hy => h.2 (low (h4 (h2 h.1.special) hy))⟩,
      fun h => ⟨h1 h.1, h3 h.2⟩⟩,
    ⟨fun h => ⟨h2 h.special, Classical.byContradiction fun no => h3 no (low h)⟩,fun h => h4 h.1 h.2⟩⟩

end Layers.Driver

theorem exact_order_difference (k : ℕ) :
    ∃ F G : ℕ → Set ℝ, (∀ i, IsClosed (F i)) ∧ (∀ i, IsClosed (G i)) ∧
      ∀ r, 1 < |r| → (ExactOrder k r ↔ r ∈ (⋃ i, F i) \ (⋃ i, G i)) := by
  obtain ⟨F,hF,eF⟩ := bounded_closed_union k
  obtain ⟨G,hG,eG⟩ := bounded_closed_union (k-1)
  exact ⟨F,G,hF,hG,fun r hr => by rw [ExactOrder,eF r hr,eG r hr]; rfl⟩

/-- The full local reduction on the exact order-k stratum, k at least two. -/
theorem exact_order_complete (k : ℕ) (hk : 1 < k) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    (F G : ℕ → Set Bits) (hF : ∀ i, IsClosed (F i)) (hG : ∀ i, IsClosed (G i)) :
    ∃ (b : ℕ) (f : Bits → ℝ), 1 < b ∧ Continuous f ∧ (∀ z, f z ∈ U) ∧
      ∀ z, (Special (f z) ↔ z ∈ ⋃ i, F i) ∧ (AtMost k (f z) ↔ z ∈ ⋃ i, F i) ∧
        (ExactOrder k (f z) ↔ z ∈ (⋃ i, F i) \ (⋃ i, G i)) ∧
        (Ratio b (f z) ↔ z ∈ (⋃ i, F i) ∩ (⋃ i, G i)) := by
  obtain ⟨g,_,_,_,_⟩ := Scene.available 0 zero_lt_one (zero_lt_one.trans hk) ho hn hu
  obtain ⟨D⟩ := driver g hk
  obtain ⟨f,cf,inside,results⟩ := D.reduce hk (changes_continuous F) (changes_continuous G)
  refine ⟨g.B,f,g.B_gt,cf,inside,fun z => ?_⟩
  have e := results z
  rw [changes_iff F hF, changes_iff G hG] at e
  exact e

end SpecialNumbers
end
