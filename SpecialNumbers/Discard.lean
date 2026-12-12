module

public import SpecialNumbers.Grid

/-!
# Forcing a gap with one child

This is enough for large scale factors. We will use the same argument
to isolate the offset when two frequencies are almost equal.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Grid
open Set
variable (g : Grid) {v η a b : ℝ} {n : ℕ} {m : ℤ}

def Discard (n : ℕ) (m : ℤ) (v : ℝ) : Prop :=
  ∃ z : ℤ, g.link n m z ∧ ∀ x ∈ g.cell (n+1) z, g.T < Int.fract (v*x)

theorem select_gap (m : ℤ) (vp : 0 < v)
    (cap : 2*v < η*g.s (n+1)) (ab : b-a+2*η < 1)
    (len : (b-a+2*η)*g.s n < v*g.w) :
    ∃ z : ℤ, g.link n m z ∧ ∃ h : ℤ, ∀ x ∈ g.cell (n+1) z,
      (h:ℝ)+b < v*x ∧ v*x < (h:ℝ)+1+a := by
  have span : b+η-(a-η) < v*(g.hi n m - g.lo n m) := by
    apply lt_of_mul_lt_mul_left _ (g.sp n).le
    rw [mul_left_comm, g.length_eq]
    linarith
  obtain ⟨x, hx, h, lo, hi⟩ := sweep_gap (a := a-η) (b := b+η)
    vp (g.ordered (g.sp n) m) (by linarith) span
  obtain ⟨z, sub, est⟩ := g.refine_point (v := v) (η := η) (n := n) (m := m) hx
    (by rwa [abs_of_pos vp])
  refine ⟨z, sub, h, fun y hy => ?_⟩
  obtain ⟨hl, hh⟩ := abs_lt.mp (est y hy)
  constructor <;> linarith

theorem cross (vp : 0 < v) (small : v < 2 * g.s n)
    {h : ℤ} (lo : v * g.lo n m < (h:ℝ)+1-g.e)
    (hi : (h:ℝ)+g.T+g.e < v * g.hi n m) : g.Discard n m v := by
  obtain ⟨x, hx, l, u⟩ := hit_interval (a := (h:ℝ)+g.T+g.e) (b := (h:ℝ)+1-g.e)
    vp (g.ordered (g.sp n) m) (by linarith [g.margin, g.e_lt, g.dp]) lo hi
  obtain ⟨z, sub, est⟩ := g.refine_point (v := v) (η := g.e) (n := n) (m := m) hx
    (by rw [abs_of_pos vp]; linarith [g.jump n])
  refine ⟨z, sub, fun y hy => ?_⟩
  obtain ⟨hl, hh⟩ := abs_lt.mp (est y hy)
  exact g.miss (z := h) (by linarith) (by linarith)

theorem large_case (m : ℤ) (vp : 0 < v) (big : (1+g.u)*g.s n ≤ v)
    (cap : v < g.d*g.s (n+1)) : g.Discard n m v := by
  suffices ∃ η, 2*v < η*g.s (n+1) ∧ g.T-0+2*η < 1 ∧
      (g.T-0+2*η)*g.s n < v*g.w by
    obtain ⟨η, bound, ab, len⟩ := this
    obtain ⟨z, sub, h, gap⟩ := g.select_gap (a := 0) (b := g.T) m vp bound ab len
    exact ⟨z, sub, fun x hx => g.miss (gap x hx).1 (by simpa using (gap x hx).2)⟩
  by_cases lg : 2*g.s n ≤ v
  · refine ⟨2*g.d, by linarith, by linarith [g.margin], ?_⟩
    linarith [mul_lt_mul_of_pos_right g.double (g.sp n), mul_le_mul_of_nonneg_right lg g.wp.le]
  · refine ⟨g.e, by linarith [g.jump n], by linarith [g.margin, g.e_lt, g.dp], ?_⟩
    linarith [mul_lt_mul_of_pos_right g.sweep (g.sp n), mul_le_mul_of_nonneg_right big g.wp.le]

theorem offset_case (m : ℤ) (low : g.d*g.s n ≤ |v|) (cap : |v| < g.d*g.s (n+1)) :
    ∃ z : ℤ, g.link n m z ∧ ∃ h : ℤ, ∀ x ∈ g.cell (n+1) z,
      (h:ℝ)+(2*g.a+g.e) < v*x ∧ v*x < (h:ℝ)+1-(2*g.a+g.e) := by
  let b := 2*g.a+g.e
  have vp := (mul_pos g.dp (g.sp n)).trans_le low
  have margins : ∃ η, 2*|v| < η*g.s (n+1) ∧ b-(-b)+2*η < 1 ∧
      (b-(-b)+2*η)*g.s n < |v| * g.w := by
    by_cases lg : 2*g.s n ≤ |v|
    · have len : b-(-b)+2*(2*g.d) < 2*g.w := by
        unfold b
        linarith [g.offset, g.double]
      refine ⟨2*g.d, by linarith, by unfold b; linarith [g.offset, g.margin], ?_⟩
      linarith [mul_lt_mul_of_pos_right len (g.sp n), mul_le_mul_of_nonneg_right lg g.wp.le]
    · refine ⟨g.e, by linarith [g.jump n], ?_, ?_⟩
      · unfold b
        linarith [g.offset, g.margin, g.e_lt, g.dp]
      · unfold b
        linarith [mul_lt_mul_of_pos_right g.offset_small (g.sp n),
          mul_le_mul_of_nonneg_right low g.wp.le]
  obtain ⟨η, bound, ab, len⟩ := margins
  obtain ⟨z, sub, h, gap⟩ := g.select_gap (a := -b) (b := b) m vp bound ab len
  refine ⟨z, sub, ?_⟩
  rcases le_total 0 v with pos|neg
  · refine ⟨h, fun x hx => ?_⟩
    simpa [b, abs_of_nonneg pos, sub_eq_add_neg] using gap x hx
  · refine ⟨-h-1, fun x hx => ?_⟩
    obtain ⟨l,u⟩ := gap x hx
    rw [abs_of_nonpos neg] at l u
    unfold b at l u
    push_cast
    constructor <;> linarith

end SpecialNumbers.Layers.Grid
end
