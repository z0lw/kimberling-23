module

public import SpecialNumbers.Streams
public import SpecialNumbers.Size
public import SpecialNumbers.Liouville
public import SpecialNumbers.RatioWindows

/-!
# Local F-sigma completeness

Every nonempty open subset of the outer region admits continuous
reductions from every countable union of closed subsets of Cantor space.
All outputs can be required to be Liouville. On the positive instances,
even a prescribed ratio works on the whole range below its threshold.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Streams Set Metric Filter MeasureTheory
open scoped Topology Classical

theorem both_in_every_open {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) :
    (∃ r ∈ U, Special r) ∧ (∃ r ∈ U, ¬ Special r) := by
  refine ⟨special_dense.inter_open_nonempty U ho hn, ?_⟩
  by_contra! h
  refine (ho.measure_pos volume hn).ne' (measure_mono_null ?_ special_outside_null)
  exact fun r hr => ⟨h r hr, (hu r hr).le⟩

namespace Streams

/-- Closed obstacles exhausting all special numbers in the outer region. -/
theorem obstacles : ∃ A : ℕ → Set ℝ, (∀ n, IsClosed (A n)) ∧
    (∀ n, volume (A n) = 0) ∧
    ∀ r : ℝ, Special r → 1 < |r| → ∃ j, ∀ n ≥ j, r ∈ A n := by
  obtain ⟨F, hF, he⟩ := special_closed_union
  let A (n : ℕ) := (⋃ j ∈ Finset.range (n+1), F j) ∩ {x : ℝ | 1 ≤ |x|}
  refine ⟨A, fun n => (isClosed_biUnion_finset (fun j _ => hF j)).inter
    (isClosed_le continuous_const continuous_abs), ?_, ?_⟩
  · intro n
    refine measure_mono_null ?_ special_outside_null
    rintro r ⟨h, hr⟩
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp h
    exact ⟨show r ∈ {x : ℝ | Special x} from he.symm ▸ mem_iUnion.mpr ⟨j, hj⟩, hr⟩
  · intro r hs hr
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show r ∈ ⋃ j, F j from he ▸ hs)
    exact ⟨j, fun n hn => ⟨mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), hj⟩, hr.le⟩⟩

structure Node (b : ℕ) where
  center : ℝ
  radius : ℝ
  pos : 0 < radius
  ratio : Ratio b center
  liouville : Liouville center
  inside : ∀ r ∈ closedBall center radius, 1 < |r| ∧ |r| < (b:ℝ)

variable {b : ℕ}

def Node.body (P : Node b) : Set ℝ := closedBall P.center P.radius

theorem node_inside (hb : 1 < b) {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r| ∧ |r| < (b:ℝ))
    {ε : ℝ} (he : 0 < ε) : ∃ P : Node b, P.body ⊆ U ∧ P.radius ≤ ε := by
  obtain ⟨x, hx, ratio, li⟩ := fixed_ratio_liouville hb ho hn
    (fun r hr => (hu r hr).1) (fun r hr => (hu r hr).2)
  obtain ⟨δ, hd, inc⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have incl : closedBall x (min δ ε) ⊆ U :=
    (closedBall_subset_closedBall (min_le_left δ ε)).trans inc
  exact ⟨⟨x, min δ ε, lt_min hd he, ratio, li, fun r hr => hu r (incl hr)⟩,
    incl, min_le_right _ _⟩

theorem child (hb : 1 < b) {A : Set ℝ} (hc : IsClosed A) (hz : volume A = 0)
    (P : Node b) (bit : Bool) {V : Set ℝ} (o : IsOpen V) (hv : Liouville P.center → P.center ∈ V)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Node b, Q.body ⊆ P.body ∧ Q.radius ≤ ε ∧
      (bit = false → Q.center = P.center) ∧
      (bit = true → ∀ x ∈ Q.body, x ∉ A) ∧ Q.body ⊆ V := by
  have h := hv P.liouville
  cases bit with
  | false =>
    obtain ⟨δ, hd, inc⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds h)
    let t := min P.radius (min ε δ)
    have sub : closedBall P.center t ⊆ P.body := closedBall_subset_closedBall (min_le_left _ _)
    exact ⟨⟨P.center, t, lt_min P.pos (lt_min he hd), P.ratio, P.liouville,
      fun r hr => P.inside r (sub hr)⟩, sub, (min_le_right _ _).trans (min_le_left _ _),
      fun _ => rfl, by simp, (closedBall_subset_closedBall
        ((min_le_right _ _).trans (min_le_right _ _))).trans inc⟩
  | true =>
    let W := ball P.center P.radius ∩ V
    have ow : IsOpen W := isOpen_ball.inter o
    have nw : W.Nonempty := ⟨P.center, mem_ball_self P.pos, h⟩
    have ne : (W \ A).Nonempty := by
      apply Set.not_subset.mp
      intro sub
      exact (ow.measure_pos volume nw).ne' (measure_mono_null sub hz)
    have below : W \ A ⊆ P.body := fun _ hx => ball_subset_closedBall hx.1.1
    obtain ⟨Q, sub, le⟩ := node_inside hb (ow.sdiff hc) ne
      (fun r hr => P.inside r (below hr)) he
    exact ⟨Q, sub.trans below, le, by simp, fun _ _ hx => (sub hx).2, fun _ hx => (sub hx).1.2⟩

def path (root : Node b) (step : Node b → ℕ → Bool → Node b) (x : Bits) : ℕ → Node b
  | 0 => root
  | n+1 => step (path root step x n) n (x n)

theorem same_nodes (root : Node b) (step : Node b → ℕ → Bool → Node b) {x y : Bits}
    {n : ℕ} (h : ∀ i < n, y i = x i) : path root step y n = path root step x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path, path, ih (fun i hi => h i (by omega)), h n (by omega)]


/-- The bit 0 preserves a special center. Bit 1 escapes a whole finite
family of obstructions. Each choice acts inside the preceding ball. -/
theorem reduce_ratio (hb : 1 < b) {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) (upper : ∀ r ∈ U, |r| < (b:ℝ)) :
    ∃ f : Bits → ℝ, Continuous f ∧ (∀ x, f x ∈ U) ∧
      (∀ x, Liouville (f x)) ∧
      ∀ x, (Special (f x) → FiniteOnes x) ∧ (FiniteOnes x → Ratio b (f x)) := by
  obtain ⟨A, hc, hz, ha⟩ := obstacles
  obtain ⟨V, ov, ev⟩ := IsGδ.setOfPred_liouville.eq_iInter_nat
  have mem (r : ℝ) (n : ℕ) (h : Liouville r) : r ∈ V n :=
    mem_iInter.mp (show r ∈ ⋂ i, V i from ev ▸ h) n
  obtain ⟨R, sub, -⟩ := node_inside hb ho hn (fun r h => ⟨hu r h, upper r h⟩) zero_lt_one
  choose step hs using fun P n bit =>
    child hb (hc n) (hz n) P bit (ov n) (mem P.center n) (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  let p := path R step
  have next (x : Bits) (n : ℕ) : p x (n+1) = step (p x n) n (x n) := rfl
  have nest (x : Bits) (n : ℕ) : (p x (n+1)).body ⊆ (p x n).body := (hs _ _ _).1
  have lim (x : Bits) : ∃ y, ∀ n, y ∈ (p x n).body := by
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (p x n).body) (nest x)
      (fun n => ⟨_, mem_closedBall_self (p x n).pos.le⟩)
      (isCompact_closedBall _ _) (fun _ => isClosed_closedBall)
    exact ⟨y, mem_iInter.mp hy⟩
  choose f hf using lim
  have inside (x) : f x ∈ U := sub (hf x 0)
  have near (x : Bits) (n : ℕ) :
      dist (f x) (p x (n+1)).center ≤ 1/((n:ℝ)+1) :=
    (mem_closedBall.mp (hf x (n+1))).trans (hs _ _ _).2.1
  refine ⟨f, ?_, inside, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (half_pos he)
    filter_upwards [prefix_nhds x (n+1)] with y hy
    have ey : p y (n+1) = p x (n+1) := same_nodes R step hy
    have h1 := near y n
    rw [ey] at h1
    apply lt_of_le_of_lt (dist_triangle_right _ _ (p x (n+1)).center)
    linarith [near x n]
  · intro x
    change f x ∈ {r | Liouville r}
    rw [ev]
    exact mem_iInter.mpr fun n => (hs (p x n) n (x n)).2.2.2.2 (hf x (n+1))
  · intro x
    constructor
    · intro h
      obtain ⟨j, hj⟩ := ha (f x) h (hu _ (inside x))
      refine ⟨j, fun n hn' => ?_⟩
      apply Bool.eq_false_iff.mpr
      intro e
      exact (hs (p x n) n (x n)).2.2.2.1 e (f x) (hf x (n+1)) (hj n hn')
    · rintro ⟨N, hN⟩
      have eq (n : ℕ) (hn' : N ≤ n) : (p x n).center = (p x N).center := by
        induction n, hn' using Nat.le_induction with
        | base => rfl
        | succ n hn' ih =>
          rw [next, (hs _ _ _).2.2.1 (hN n hn'), ih]
      have e : f x = (p x N).center := by
        apply dist_le_zero.mp
        by_contra! hp
        obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hp
        have hn'' := near x (n+N)
        rw [eq _ (by omega)] at hn''
        refine hn'.not_ge (hn''.trans (one_div_le_one_div_of_le (by positivity) ?_))
        simp
      rw [e]
      exact (p x N).ratio

end Streams

/-- A single reduction simultaneously controls the fixed-ratio question
and the unrestricted question, with every output Liouville. -/
theorem fixed_ratio_complete {b : ℕ} (hb : 1 < b) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    (upper : ∀ r ∈ U, |r| < (b:ℝ)) (F : ℕ → Set Bits) (hc : ∀ j, IsClosed (F j)) :
    ∃ f : Bits → ℝ, Continuous f ∧ (∀ x, f x ∈ U) ∧ (∀ x, Liouville (f x)) ∧
      ∀ x, (Ratio b (f x) ↔ x ∈ ⋃ j, F j) ∧ (Special (f x) ↔ x ∈ ⋃ j, F j) := by
  obtain ⟨g, cg, ig, lg, eg⟩ := reduce_ratio hb ho hn hu upper
  refine ⟨g ∘ changes F, cg.comp (changes_continuous F), fun x => ig _, fun x => lg _, ?_⟩
  intro x
  have yes := (changes_iff F hc x).mpr
  have no := (changes_iff F hc x).mp
  exact ⟨⟨fun h => no ((eg _).1 h.special), fun h => (eg _).2 (yes h)⟩,
    ⟨fun h => no ((eg _).1 h), fun h => ((eg _).2 (yes h)).special⟩⟩

theorem liouville_complete {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) (F : ℕ → Set Bits) (hc : ∀ j, IsClosed (F j)) :
    ∃ f : Bits → ℝ, Continuous f ∧ (∀ x, f x ∈ U) ∧ (∀ x, Liouville (f x)) ∧
      ∀ x, Special (f x) ↔ x ∈ ⋃ j, F j := by
  obtain ⟨r, hr⟩ := hn
  obtain ⟨b, hb⟩ := exists_nat_gt |r|
  have big : 1 < b := by exact_mod_cast (hu _ hr).trans hb
  let V := U ∩ {t : ℝ | |t| < (b:ℝ)}
  have o : IsOpen V := ho.inter (isOpen_lt continuous_abs continuous_const)
  obtain ⟨f, cf, vf, lf, ef⟩ := fixed_ratio_complete big o ⟨r, hr, hb⟩
    (fun t ht => hu t ht.1) (fun _ ht => ht.2) F hc
  exact ⟨f, cf, fun x => (vf x).1, lf, fun x => (ef x).2⟩

/-- The constant-coefficient recurrence problem is locally F-sigma complete,
including on each of the two signs, under continuous reductions from Cantor space. -/
theorem special_complete {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) (F : ℕ → Set Bits) (hc : ∀ j, IsClosed (F j)) :
    ∃ f : Bits → ℝ, Continuous f ∧ (∀ x, f x ∈ U) ∧
      ∀ x, Special (f x) ↔ x ∈ ⋃ j, F j := by
  obtain ⟨f, c, i, _, e⟩ := liouville_complete ho hn hu F hc
  exact ⟨f, c, i, e⟩

end SpecialNumbers
end
