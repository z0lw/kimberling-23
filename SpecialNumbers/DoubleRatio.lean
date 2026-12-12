module

public import SpecialNumbers.Switch
public import SpecialNumbers.ExactDimension

/-!
# The same geometric ratio at both signs

Retain many children on which an integer multiple of the reference
power has small reflected phase. The number retained at each level is
still enough for any requested dimension below one.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Layers

namespace Layers.Scene
variable {U : Set ℝ} (g : Scene 1 U) {M : ℕ}

theorem scale_one (n) : g.s n = (g.B:ℝ)^(g.N+n) := by
  rw [g.freq]
  simp [B,Q]

theorem double_children (h : g.Rich M) (n : ℕ) (m : ℤ) :
    ∃ f : Fin M → ℤ, Function.Injective f ∧ (∀ j, g.link n m (f j)) ∧
      ∀ j, ∀ x ∈ g.cell (n+1) (f j), Int.fract (-(g.V n:ℝ)*x) ≤ g.w := by
  let v := (g.V n:ℝ)
  have vp : 0 < v := Nat.cast_pos.mpr (g.V_pos n)
  have e : v = (g.D:ℝ)*(g.B:ℝ)^(g.N+n) := by simp [v,V]
  have span : 8 ≤ v*(g.hi n m - g.lo n m) := by
    rw [e,← g.scale_one n,mul_assoc,g.length_eq]
    exact g.D_width
  let z : ℤ := ⌈v*g.lo n m⌉+1
  let a := ((z:ℝ)-g.w)/v
  let b := (z:ℝ)/v
  have zl : v*g.lo n m + 1 ≤ (z:ℝ) := by
    unfold z
    push_cast
    linarith [Int.le_ceil (v*g.lo n m)]
  have zh : (z:ℝ) < v*g.lo n m + 2 := by
    unfold z
    push_cast
    linarith [Int.ceil_lt_add_one (v*g.lo n m)]
  have sub : Icc a b ⊆ g.cell n m :=
    Icc_subset_Icc ((le_div_iff₀' vp).mpr (by linarith [g.w1]))
      ((div_le_iff₀' vp).mpr (by linarith))
  have room : (M:ℝ)+2 ≤ g.s (n+1)*(b-a) := by
    have width : b-a = g.w/v := by unfold b a; rw [← sub_div]; ring
    rw [width,← mul_div_assoc,le_div_iff₀ vp,g.scale_one,← add_assoc,pow_succ,e]
    have dp : (0:ℝ) < g.D := Nat.cast_pos.mpr g.D_pos
    have bound : ((M:ℝ)+2)*g.D ≤ g.w*g.B := by
      unfold Rich at h
      linarith [mul_le_mul_of_nonneg_right h dp.le,
        mul_lt_mul_of_pos_right g.D_small g.bp, mul_pos g.wp g.bp]
    linarith [mul_le_mul_of_nonneg_right bound (pow_nonneg g.bp.le (g.N+n))]
  obtain ⟨f,inj,inside⟩ := g.count (g.sp (n+1)) room
  refine ⟨f,inj,fun j => (inside j).trans sub,fun j x hx => ?_⟩
  obtain ⟨lx,hx'⟩ := inside j hx
  have lo : (z:ℝ)-g.w ≤ v*x := (div_le_iff₀' vp).mp lx
  have hi : v*x ≤ (z:ℝ) := (le_div_iff₀' vp).mp hx'
  change Int.fract (-v*x) ≤ g.w
  rw [← Int.fract_add_intCast _ z, Int.fract_eq_self.mpr
    ⟨by linarith,by linarith [g.w1]⟩]
  linarith

theorem double_tree (br : g.Rich M) (H : ℕ) :
    ∃ T : g.toGrid.Tree H M, ∀ y : ℕ → Fin M, ∀ t : ℝ,
      (∀ i, t ∈ g.cell i (T.follow g.root y i)) →
       ∃ b : ℕ, 1 < b ∧ Ratio b (slope t) ∧ Ratio b (-slope t) := by
  choose f inj legal good using g.double_children br
  let T : g.toGrid.Tree H M := ⟨f,legal,fun _ =>
    ⟨Fin.castLEEmb (Nat.le_add_right H 2),fun _ _ => inj _ _⟩⟩
  refine ⟨T,fun y t path => ⟨g.B,g.B_gt,?_,?_⟩⟩
  · apply (ratio_iff_arcs g.B_gt (g.outer (path 0))).mpr
    refine ⟨g.B^g.N,pow_pos (zero_lt_one.trans g.B_gt) _,fun n => ?_⟩
    have z := (g.arc (g.sp n) (path n)).2.trans_lt (g.inside t (path 0)).2.1
    rw [g.scale_one] at z
    rw [← pow_add, Nat.cast_pow]
    simpa only [slope,inv_inv,neg_mul_neg,abs_neg] using z
  · have outer : 1 < |-slope t| := by rw [abs_neg]; exact g.outer (path 0)
    apply (ratio_iff_arcs g.B_gt outer).mpr
    refine ⟨g.V 0,g.V_pos 0,fun n => ?_⟩
    have e : g.V 0 * g.B ^ n = g.V n := by rw [V,V,add_zero,mul_assoc,← pow_add]
    rw [e]
    have z := good n (T.follow g.root y n) (y n) t (path (n+1))
    have small : g.w < |t| := by linarith [g.ap,(g.inside t (path 0)).2.1]
    simpa only [slope,inv_neg,inv_inv,neg_neg] using z.trans_lt small

end Layers.Scene

theorem both_signs_ratio_dimension {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ∃ b : ℕ, 1 < b ∧ Ratio b r ∧ Ratio b (-r)} = 1 :=
  offset_dimension 1 (by decide) (o := 0) (by decide) ho hn hu
    (P := fun r => ∃ b : ℕ, 1 < b ∧ Ratio b r ∧ Ratio b (-r))
    (fun g _ H br => g.double_tree br H)

end SpecialNumbers
end
