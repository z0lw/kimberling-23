module

public import SpecialNumbers.Phase

/-!
# Consecutive and nonconsecutive refinements

For an exact-order reduction a zero in the first stream must leave
every intermediate reference constraint in place. A one may skip any
number of constraints and exclude a word of arbitrary order.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set Filter

structure Cell where
  level : ℕ
  tag : ℤ

namespace Grid
variable (g : Grid)

def body (P : Cell) := g.cell P.level P.tag

structure Chain (P R : Cell) : Prop where
  le : P.level ≤ R.level
  sub : g.body R ⊆ g.body P
  all : ∀ i, P.level ≤ i → i ≤ R.level → ∃ z, g.body R ⊆ g.cell i z

theorem refl (P : Cell) : g.Chain P P := by
  refine ⟨le_rfl, Subset.rfl, fun i lo hi => ?_⟩
  rw [le_antisymm hi lo]
  exact ⟨P.tag, Subset.rfl⟩

theorem single (P : Cell) {z : ℤ} (h : g.link P.level P.tag z) :
    g.Chain P ⟨P.level+1,z⟩ := by
  refine ⟨Nat.le_succ _, h, fun i lo hi => ?_⟩
  change i ≤ P.level+1 at hi
  rcases (show i = P.level ∨ i = P.level+1 by omega) with e|e
  · exact ⟨P.tag, by rw [e]; exact h⟩
  · exact ⟨z, by rw [e]; exact Subset.rfl⟩

theorem Chain.trans {g : Grid} {P R S : Cell} (a : g.Chain P R) (b : g.Chain R S) :
    g.Chain P S := by
  refine ⟨a.le.trans b.le, b.sub.trans a.sub, fun i l h => ?_⟩
  rcases le_total i R.level with hi | hi
  · obtain ⟨z,sub⟩ := a.all i l hi
    exact ⟨z, b.sub.trans sub⟩
  · exact b.all i hi h

theorem fill (P : Cell) {j : ℕ} (le : P.level ≤ j) : ∃ z, g.Chain P ⟨j,z⟩ := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨P.tag, g.refl P⟩
  | succ n _ ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨u,hu⟩ := g.one n z
    exact ⟨u, hz.trans (g.single ⟨n,z⟩ hu)⟩

theorem implement (P : Cell) (D : g.Restriction) (le : P.level ≤ D.early)
    {v : ℝ} (hit : g.Rejects D v) :
    ∃ R, P.level < R.level ∧ g.Chain P R ∧
      ∀ x ∈ g.body R, g.T < Int.fract (v*x) := by
  obtain ⟨m,front⟩ := g.fill P le
  let u := D.first m
  have early : g.Chain ⟨D.early,m⟩ ⟨D.early+1,u⟩ := g.single _ (D.first_ok m)
  obtain ⟨z,middle⟩ := g.fill ⟨D.early+1,u⟩ D.lt
  have final := g.single ⟨D.late,z⟩ (D.last_ok z)
  exact ⟨_, (le.trans D.lt.le).trans_lt (Nat.lt_succ_self _),
    ((front.trans early).trans middle).trans final, hit _ _ middle.sub⟩

theorem inside_interval {l h : ℝ} (lt : l < h) (N : ℕ) :
    ∃ R : Cell, N < R.level ∧ g.body R ⊆ Icc l h := by
  obtain ⟨j,hn,hj⟩ := ((eventually_gt_atTop N).and
    ((g.large.atTop_mul_const (sub_pos.mpr lt)).eventually (eventually_gt_atTop 3))).exists
  obtain ⟨f,_,ok⟩ := g.count (g.sp j) (M := 1) (l := l) (h := h)
    (by change 3 < g.s j*(h-l) at hj; norm_num; linarith)
  exact ⟨⟨j,f 0⟩,hn,ok 0⟩

theorem skip (P : Cell) (v : words) :
    ∃ R, P.level < R.level ∧ g.body R ⊆ g.body P ∧
      ∃ i, ∀ x ∈ g.body R, g.T < Int.fract ((v.val i:ℝ)*x) := by
  let l := g.lo P.level P.tag
  let h := g.hi P.level P.tag
  have len : 0 < h-l := sub_pos.mpr (g.ordered (g.sp P.level) P.tag)
  obtain ⟨i,hi⟩ := exists_nat_gt (3/(h-l))
  let q := (v.val i:ℝ)
  have qp : 0 < q := Nat.cast_pos.mpr (v.property.1 i)
  have span : 3 < q*(h-l) :=
    (div_lt_iff₀ len).mp (hi.trans_le (Nat.cast_le.mpr (v.property.2.1.id_le i)))
  let z := ⌈q*l⌉
  let a := (1-g.T)/3
  have ap : 0 < a := by unfold a; linarith [g.t1]
  have left : q*l ≤ (z:ℝ) := Int.le_ceil _
  have right : (z:ℝ) < q*l+1 := Int.ceil_lt_add_one _
  have gap : ((z:ℝ)+g.T+a)/q < ((z:ℝ)+1-a)/q := by
    rw [div_lt_div_iff_of_pos_right qp]
    unfold a
    linarith [g.t1]
  obtain ⟨R,lt,sub⟩ := g.inside_interval gap P.level
  refine ⟨R,lt,sub.trans (Icc_subset_Icc ?_ ?_),i, fun x hx => ?_⟩
  · exact (le_div_iff₀' qp).mpr (by linarith [g.tp])
  · exact (div_le_iff₀' qp).mpr (by linarith)
  · obtain ⟨lb,ub⟩ := sub hx
    have lo := (div_le_iff₀' qp).mp lb
    have up := (le_div_iff₀' qp).mp ub
    change g.T < Int.fract (q*x)
    exact g.miss (z := z) (by linarith) (by linarith)

end Grid
end SpecialNumbers.Layers
end
