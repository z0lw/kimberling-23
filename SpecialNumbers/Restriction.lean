module

public import SpecialNumbers.Narrow

/-!
# Two selected transitions at arbitrary depth

Every possible parent can implement the restriction. Only the two
indicated levels are constrained. Under any intervening refinements
the final child excludes a symbol of the target word.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Grid
open Set Fast

structure Restriction (g : Grid) where
  early : ℕ
  late : ℕ
  lt : early < late
  first : ℤ → ℤ
  last : ℤ → ℤ
  first_ok : ∀ m, g.link early m (first m)
  last_ok : ∀ m, g.link late m (last m)

variable (g : Grid)

def Rejects (P : g.Restriction) (v : ℝ) : Prop :=
  ∀ m z, g.cell P.late z ⊆ g.cell (P.early+1) (P.first m) →
    ∀ x ∈ g.cell (P.late+1) (P.last z), g.T < Int.fract (v*x)

theorem make {n j : ℕ} {v : ℝ} (lt : n < j)
    (step : ∀ m, ∃ u, g.link n m u ∧
      ∀ z, g.cell j z ⊆ g.cell (n+1) u → g.Discard j z v) :
    ∃ P : g.Restriction, P.early = n ∧ g.Rejects P v := by
  choose f valid needed using step
  have second (z) : ∃ w, g.link j z w ∧ (g.Discard j z v →
      ∀ x ∈ g.cell (j+1) w, g.T < Int.fract (v*x)) := by
    by_cases h : g.Discard j z v
    · obtain ⟨w, hw, he⟩ := h
      exact ⟨w, hw, fun _ => he⟩
    · obtain ⟨w, hw⟩ := g.one j z
      exact ⟨w, hw, fun h' => (h h').elim⟩
  choose h good hit using second
  exact ⟨⟨n,j,lt,f,h,valid,good⟩, rfl, fun m z sub => hit z (needed m z sub)⟩

theorem paired {v : ℝ} {j : ℕ} (vp : 0 < v) (low : g.d*g.s (j+1) ≤ v)
    (cap : v < g.d*g.s (j+1+1))
    (away : (1+g.u)*g.s (j+1) ≤ v ∨ v ≤ (1-g.u)*g.s (j+1)) :
    ∃ P : g.Restriction, P.early = j ∧ g.Rejects P v := by
  apply g.make (Nat.lt_succ_self j)
  intro m
  rcases away with h|h
  · obtain ⟨z, sub⟩ := g.one j m
    exact ⟨z, sub, fun w _ => g.large_case w vp h cap⟩
  · obtain ⟨z, sub, hit⟩ := g.small_case m low h
    refine ⟨z, sub, fun w hw => ?_⟩
    rwa [g.unique (g.sp (j+1)) hw]

theorem exclude (N : ℕ) {v : ℝ} (big : g.d*g.s (N+1) ≤ v)
    (far : ∀ i, g.d*g.s N ≤ |v-g.s i|) :
    ∃ P : g.Restriction, N ≤ P.early ∧ g.Rejects P v := by
  have vp := (mul_pos g.dp (g.sp (N+1))).trans_le big
  obtain ⟨j, hj, low, cap⟩ := g.index big
  by_cases away : (1+g.u)*g.s j ≤ v ∨ v ≤ (1-g.u)*g.s j
  · cases j with
    | zero => omega
    | succ j =>
      obtain ⟨P, e, h⟩ := g.paired vp low cap away
      exact ⟨P, by omega, h⟩
  push Not at away
  obtain ⟨l, hl, lower, upper⟩ := g.index (far j)
  have near : |v-g.s j| < g.d*g.s j := by
    rw [abs_lt]
    constructor <;> linarith [away.1, away.2, mul_lt_mul_of_pos_right g.u_lt (g.sp j)]
  have lj : l < j :=
    g.inc.lt_iff_lt.mp (lt_of_mul_lt_mul_left (lower.trans_lt near) g.dp.le)
  have vs : v < 2 * g.s j := by
    linarith [away.1, mul_lt_mul_of_pos_right (by linarith [g.u_lt,g.small] : g.u < 1) (g.sp j)]
  obtain ⟨P, pe, ok⟩ := g.make lj (fun m => g.near_case m vp vs lower upper)
  exact ⟨P, pe.symm ▸ hl, ok⟩

/-- The first transition can be set after any given finite history. -/
theorem exclude_word {A k : ℕ} (ha : 1 < A) (freq : ∀ n, ∃ i, g.s n = (Q A k i : ℝ))
    (N : ℕ) {v : ℕ → ℕ} (h : v ∈ boundedWords (k-1)) :
    ∃ P : g.Restriction, N ≤ P.early ∧ ∃ i, g.Rejects P (v i) := by
  obtain ⟨pos, mono, d, _, le, c, law⟩ := h
  obtain ⟨C, hc⟩ := exists_nat_gt (g.d*g.s (N+1))
  obtain ⟨i, hi, far⟩ := far_symbol ha pos mono law (by omega : d < k) C C
  have big : g.d*g.s (N+1) ≤ (v i:ℝ) :=
    hc.le.trans (Nat.cast_le.mpr (hi.trans (mono.id_le i)))
  have diff (j) : g.d*g.s N ≤ |(v i:ℝ)-g.s j| := by
    refine (mul_le_mul_of_nonneg_left (g.inc.monotone (Nat.le_succ N)) g.dp.le).trans
      (hc.le.trans ?_)
    obtain ⟨l,hl⟩ := freq j
    rw [hl]
    rcases far l with low|high
    · have lt : (v i:ℝ)+C < Q A k l := by exact_mod_cast low
      linarith [neg_le_abs ((v i:ℝ)-Q A k l)]
    · have lt : (Q A k l:ℝ)+C < v i := by exact_mod_cast high
      linarith [le_abs_self ((v i:ℝ)-Q A k l)]
  obtain ⟨P, np, hP⟩ := g.exclude N big diff
  exact ⟨P, np, i, hP⟩

end SpecialNumbers.Layers.Grid
end
