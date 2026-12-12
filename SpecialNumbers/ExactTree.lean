module

public import SpecialNumbers.Paths

/-!
# A family of slopes of exactly the prescribed least order

A countable schedule excludes every smaller-order word. Distinct inputs
are separated geometrically, with an explicit constant independent of
the number of initial equal digits.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Scene
open Set Grid
variable {k M : ℕ} {U : Set ℝ} (g : Scene k U)

theorem exact_tree (hk : 1 < k) (br : g.Branches M) (H : ℕ) :
    ∃ T : g.toGrid.Tree H M, ∀ y : ℕ → Fin M, ∀ t : ℝ,
      (∀ i, t ∈ g.cell i (T.follow g.root y i)) → ExactOrder k (slope t) := by
  obtain ⟨f,surj⟩ := low_list hk
  choose pick after kills using fun i N => g.plan (f i) N
  let P := Grid.run H pick
  have sep (i) : (P i).late + (H+2) ≤ (P (i+1)).early := by
    unfold P
    rw [Grid.run]
    exact after _ _
  let S : g.toGrid.Schedule H := ⟨P,sep⟩
  obtain ⟨T, ok⟩ := S.tree br
  refine ⟨T, fun y t path => ⟨g.upper (path 0) (l := 0) (fun n _ => ⟨_,path n⟩),
    g.lower (path 0) ?_⟩⟩
  intro v hv
  obtain ⟨i, eq⟩ := surj ⟨v,hv⟩
  have killed : ∃ j, g.Rejects (P i) (v j) := by
    have et : v = (f i).val := (congrArg Subtype.val eq).symm
    rw [et]
    unfold P
    cases i <;> rw [Grid.run] <;> exact kills _ _
  obtain ⟨j, hit⟩ := killed
  exact ⟨j, T.excluded (ok i) hit path⟩

section
variable {o : ℕ} (g : Scene k U o)

theorem slope_separation {x y : ℝ} (hx : x ∈ g.cell 0 g.root) (hy : y ∈ g.cell 0 g.root) :
    |x-y| ≤ |slope x - slope y| := by
  have nx : -x ≠ 0 := neg_ne_zero.mpr (_root_.abs_pos.mp (g.abs_pos hx))
  have ny : -y ≠ 0 := neg_ne_zero.mpr (_root_.abs_pos.mp (g.abs_pos hy))
  rw [slope, slope, inv_sub_inv nx ny, abs_div, abs_mul, abs_neg, abs_neg,
    show -y - -x = x-y by ring]
  apply le_div_iff₀ (mul_pos (g.abs_pos hx) (g.abs_pos hy)) |>.mpr
  have small := mul_le_mul ((g.abs_lt hx).trans g.t1).le ((g.abs_lt hy).trans g.t1).le
    (abs_nonneg _) zero_le_one
  simpa using mul_le_mul_of_nonneg_left small (abs_nonneg (x-y))

theorem separated_of_tree {P : ℝ → Prop} (mp : 0 < M) {H : ℕ}
    (T : g.toGrid.Tree H M) (good : ∀ y : ℕ → Fin M, ∀ t : ℝ,
      (∀ i, t ∈ g.cell i (T.follow g.root y i)) → P (slope t)) :
    ∃ (f : (ℕ → Fin (M^H)) → ℝ) (C : ℝ), 0 < C ∧
      (∀ x, f x ∈ U ∧ P (f x)) ∧
      ∀ x y n, x n ≠ y n → 1 ≤ C * |f x - f y| * ((g.B:ℝ)^(H+2))^n := by
  obtain ⟨stream, sep⟩ := T.encode mp g.root
  choose t path using fun x => T.limit g.root (stream x)
  let b := (g.B:ℝ)
  let L := H+2
  have bp : 0 < b := g.bp
  have wp : 0 < 1-g.w := sub_pos.mpr g.w1
  let C := 2*b^(g.N+L)/(1-g.w)
  refine ⟨fun x => slope (t x), C, by unfold C; positivity,
    fun x => ⟨g.mem (path x 0), good (stream x) _ (path x)⟩, fun x y n ne => ?_⟩
  obtain ⟨j, le, diff⟩ := sep x y n ne
  have z := g.separated (g.sp j) (path x j) (path y j) diff
  have bound : 1 - g.w ≤ 2*b^(g.N+(n+1)*L) * |slope (t x) - slope (t y)| := by
    refine z.trans (mul_le_mul ?_ (g.slope_separation (path x 0) (path y 0))
      (abs_nonneg _) (by positivity))
    exact (g.scale j).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ g.big.le (Nat.add_le_add_left le _)) (by norm_num))
  have e : b^(g.N+(n+1)*L) = b^(g.N+L)*(b^L)^n := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e] at bound
  change 1 ≤ (2*b^(g.N+L)/(1-g.w)) * |slope (t x) - slope (t y)| * (b^L)^n
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ wp]
  linarith

end

theorem separated_family (hk : 1 < k) (br : g.Branches M) (mp : 0 < M) (H : ℕ) :
    ∃ (f : (ℕ → Fin (M^H)) → ℝ) (C : ℝ), 0 < C ∧
      (∀ x, f x ∈ U ∧ ExactOrder k (f x)) ∧
      ∀ x y n, x n ≠ y n → 1 ≤ C * |f x - f y| * ((g.B:ℝ)^(H+2))^n := by
  obtain ⟨T,good⟩ := g.exact_tree hk br H
  exact g.separated_of_tree mp T good

end SpecialNumbers.Layers.Scene
end
