module

public import SpecialNumbers.Tiles

/-!
# A rapidly refining sequence of grids

Every point in the current interval can be replaced by a complete child
with an explicit loss in any prescribed phase. The gaps used to discard
a symbol are strict, so no convention about endpoints is needed.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set

structure Grid extends Band where
  s : ℕ → ℝ
  sp : ∀ n, 0 < s n
  jump : ∀ n, 4*s n < toBand.e*s (n+1)

namespace Grid
variable (g : Grid)

abbrev cell (n : ℕ) (m : ℤ) := g.tile (g.s n) m
abbrev lo (n : ℕ) (m : ℤ) := g.left (g.s n) m
abbrev hi (n : ℕ) (m : ℤ) := g.right (g.s n) m
def link (n : ℕ) (m z : ℤ) := g.cell (n+1) z ⊆ g.cell n m

theorem length_eq (n : ℕ) (m : ℤ) : g.s n * (g.hi n m - g.lo n m) = g.w :=
  g.width_eq (g.sp n) m

theorem fast (n : ℕ) : 4 * g.s n < g.s (n+1) := by
  have h := mul_lt_mul_of_pos_right g.e1 (g.sp (n+1))
  linarith [g.jump n]

theorem inc : StrictMono g.s := by
  apply strictMono_nat_of_lt_succ
  intro i
  linarith [g.fast i, g.sp i]

theorem large : Filter.Tendsto g.s Filter.atTop Filter.atTop := by
  have bound (n) : g.s 0 * (2:ℝ)^n ≤ g.s n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [g.fast n, g.sp n]
  exact Filter.tendsto_atTop_mono bound
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop (g.sp 0))

theorem index {v : ℝ} {n : ℕ} (h : g.d * g.s n ≤ v) :
    ∃ j ≥ n, g.d * g.s j ≤ v ∧ v < g.d * g.s (j+1) := by
  obtain ⟨l, hl⟩ := ((g.large.const_mul_atTop g.dp).eventually (Filter.eventually_gt_atTop v)).exists
  have ex : ∃ i, v < g.d * g.s i := ⟨l, hl⟩
  let i := Nat.find ex
  have ei : v < g.d * g.s i := Nat.find_spec ex
  have le : n < i := by
    by_contra! bad
    exact ei.not_ge ((mul_le_mul_of_nonneg_left (g.inc.monotone bad) g.dp.le).trans h)
  have hi : ¬ v < g.d * g.s (i-1) := Nat.find_min ex (show i-1 < i by omega)
  exact ⟨i-1, by omega, not_lt.mp hi, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩

theorem room (n : ℕ) (m : ℤ) :
    4 ≤ g.s (n+1)*(g.hi n m - g.lo n m) := by
  apply le_of_mul_le_mul_left _ (g.sp n)
  rw [mul_left_comm, g.length_eq]
  linarith [g.jump n, mul_lt_mul_of_pos_right g.e_lt_w (g.sp (n+1))]

theorem one (n : ℕ) (m : ℤ) : ∃ z, g.link n m z := by
  obtain ⟨z, sub, _⟩ := g.close (g.sp (n+1)) (g.room n m) (g.at_left (g.sp n) m)
  exact ⟨z, sub⟩

theorem refine_point {v η x : ℝ} {n : ℕ} {m : ℤ} (hx : x ∈ g.cell n m)
    (cap : 2 * |v| < η * g.s (n+1)) :
    ∃ z : ℤ, g.link n m z ∧ ∀ y ∈ g.cell (n+1) z, |v*y-v*x| < η := by
  obtain ⟨z, sub, est⟩ := g.close (g.sp (n+1)) (g.room n m) hx
  refine ⟨z, sub, fun y hy => ?_⟩
  have h := mul_le_mul_of_nonneg_right (est y hy) (abs_nonneg v)
  apply lt_of_mul_lt_mul_right _ (g.sp (n+1)).le
  refine lt_of_eq_of_lt ?_ (h.trans_lt cap)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (g.sp (n+1))]
  ring

/-- Find a point of a real interval with strict phase bounds. -/
theorem hit_interval {l h v a b : ℝ} (vp : 0 < v) (lt : l < h)
    (ab : a < b) (lo : v*l < b) (hi : a < v*h) :
    ∃ x ∈ Icc l h, a < v*x ∧ v*x < b := by
  have e : max a (v*l) < min b (v*h) :=
    max_lt (lt_min ab hi) (lt_min lo (mul_lt_mul_of_pos_left lt vp))
  obtain ⟨y, low, high⟩ := exists_between e
  obtain ⟨ay, ly⟩ := max_lt_iff.mp low
  obtain ⟨yb, yh⟩ := lt_min_iff.mp high
  exact ⟨y/v, ⟨(le_div_iff₀' vp).mpr ly.le, (div_le_iff₀' vp).mpr yh.le⟩,
    by rw [mul_div_cancel₀ _ vp.ne']; exact ⟨ay, yb⟩⟩

/-- Avoid every translate of [a,b]. The interval of possible phases need
only be longer than b−a, not a full turn. -/
theorem sweep_gap {l h v a b : ℝ} (vp : 0 < v) (lt : l < h)
    (ab : b-a < 1) (len : b-a < v*(h-l)) :
    ∃ x ∈ Icc l h, ∃ z : ℤ, (z:ℝ)+b < v*x ∧ v*x < (z:ℝ)+1+a := by
  let z := ⌊v*l-a⌋
  have ha : (z:ℝ) ≤ v*l-a := Int.floor_le _
  have hb : v*l-a < (z:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨x, hx, e⟩ := hit_interval (a := (z:ℝ)+b) (b := (z:ℝ)+1+a) vp lt
    (by linarith) (by linarith) (by linarith)
  exact ⟨x, hx, z, e⟩

theorem miss {v x : ℝ} {z : ℤ} (low : (z:ℝ)+g.T < v*x) (high : v*x < (z:ℝ)+1) :
    g.T < Int.fract (v*x) := by
  rw [Int.fract, Int.floor_eq_iff.mpr (show (z:ℝ) ≤ v*x ∧ v*x < (z:ℝ)+1 from
    ⟨by linarith [g.tp], high⟩)]
  linarith

end Grid
end SpecialNumbers.Layers
end
