module

public import SpecialNumbers.Discard

/-!
# Excluding a symbol at two levels

At small scale factors, the spaces between successive images of the
children are shorter than a forbidden band. For a near match, first
move the offset phase away from the origin, then use the two endpoints
of the final parent. No choices in the intervening levels are lost.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Grid
open Set
variable (g : Grid) {v : ℝ} {n j : ℕ}

theorem small_case (m : ℤ) (low : g.d*g.s (n+1) ≤ v)
    (small : v ≤ (1-g.u)*g.s (n+1)) :
    ∃ z, g.link n m z ∧ g.Discard (n+1) z v := by
  have vp := (mul_pos g.dp (g.sp (n+1))).trans_le low
  have vs : v < g.s (n+1) := by
    linarith [mul_pos g.up (g.sp (n+1))]
  have span : 10 < v * (g.hi n m - g.lo n m) := by
    apply lt_of_mul_lt_mul_left _ (g.sp n).le
    rw [mul_left_comm, g.length_eq]
    linarith [mul_lt_mul_of_pos_right g.product (g.sp (n+1)),
      mul_le_mul_of_nonneg_right low g.wp.le, g.jump n, g.sp n]
  let t := v/g.s (n+1)
  have tp : 0 < t := div_pos vp (g.sp _)
  have lim : t ≤ 1-g.u := (div_le_iff₀ (g.sp _)).mpr small
  have t1 : t < 1 := by linarith [g.up]
  have comp : t*(1-g.w) < 1-g.T-2*g.e :=
    (mul_le_mul_of_nonneg_right lim (sub_nonneg.mpr g.w1.le)).trans_lt g.gap
  let h : ℤ := ⌈v*g.lo n m⌉+2
  have hlo : v*g.lo n m+2 ≤ (h:ℝ) := by
    unfold h
    push_cast
    linarith [Int.le_ceil (v*g.lo n m)]
  have hhi : (h:ℝ) < v*g.lo n m+3 := by
    unfold h
    push_cast
    linarith [Int.ceil_lt_add_one (v*g.lo n m)]
  let y := ((h:ℝ)+g.T+g.e)/t - g.a - g.w
  let z := ⌊y⌋+1
  have hr : (h:ℝ)+g.T+g.e < t*((z:ℝ)+g.a+g.w) := by
    apply (div_lt_iff₀' tp).mp
    have e : y < (z:ℝ) := by simp [z]
    unfold y at e
    linarith
  have hl : t*((z:ℝ)+g.a) < (h:ℝ)+1-g.e := by
    have e : (z:ℝ) ≤ y+1 := by
      unfold z
      push_cast
      linarith [Int.floor_le y]
    have e' : (z:ℝ)+g.a+g.w-1 ≤ ((h:ℝ)+g.T+g.e)/t := by
      unfold y at e
      linarith
    linarith [(le_div_iff₀' tp).mp e']
  have left : v*g.lo (n+1) z = t*((z:ℝ)+g.a) := by
    unfold lo Band.left t
    ring
  have right : v*g.hi (n+1) z = t*((z:ℝ)+g.a+g.w) := by
    unfold hi Band.right t
    ring
  have len : t*g.w < 1 :=
    (mul_lt_mul_of_pos_right t1 g.wp).trans_le (by simpa using g.w1.le)
  refine ⟨z, Icc_subset_Icc ?_ ?_, g.cross vp (by linarith)
    (h := h) (by rwa [left]) (by rwa [right])⟩
  · apply le_of_mul_le_mul_left _ vp
    rw [left]
    linarith [g.tp, g.ep]
  · apply le_of_mul_le_mul_left _ vp
    rw [right]
    linarith [g.ep]

theorem near_case (m : ℤ) (vp : 0 < v) (vs : v < 2*g.s j)
    (low : g.d*g.s n ≤ |v-g.s j|) (cap : |v-g.s j| < g.d*g.s (n+1)) :
    ∃ z, g.link n m z ∧ ∀ w, g.cell j w ⊆ g.cell (n+1) z → g.Discard j w v := by
  obtain ⟨z, sub, h, safe⟩ := g.offset_case m low cap
  refine ⟨z, sub, fun w hw => g.cross vp vs (h := w+h) ?_ ?_⟩
  · have le := (safe _ (hw (g.at_left (g.sp j) w))).2
    have e := g.left_eq (g.sp j) w
    unfold lo
    push_cast
    linarith [g.ap]
  · have le := (safe _ (hw (g.at_right (g.sp j) w))).1
    have e := g.right_eq (g.sp j) w
    have ew : g.w = g.T-3*g.a := rfl
    unfold hi
    push_cast
    linarith

end SpecialNumbers.Layers.Grid
end
