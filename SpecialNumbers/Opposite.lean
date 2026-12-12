module

public import SpecialNumbers.Shadow
public import SpecialNumbers.Reflection
public import SpecialNumbers.ExactDimension

/-!
# Excluding the opposite sign at the same order

An exact hit v = Q_j can be forbidden for the reflected slope by
choosing a child near the left end of a cell. A distant symbol v can
be forbidden by applying the existing exclusion lemma to v ± 1.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set Grid

theorem reflected_arc {x v : ℝ} (small : |x| < 1)
    (h : Int.fract (v * -x) < |x|) : Int.fract (v*x+|x|) ≤ |x| := by
  have z : v*x+|x| = (|x| - Int.fract (v * -x)) + ((-⌊v * -x⌋ : ℤ) : ℝ) := by
    rw [Int.fract,Int.cast_neg]
    ring
  have p := Int.fract_nonneg (v * -x)
  rw [z, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  linarith

theorem Grid.reflected_hit (g : Grid) (j N : ℕ) (lt : N < j) :
    ∃ P : g.Restriction, N ≤ P.early ∧ g.Rejects P (-g.s j) := by
  have last (z : ℤ) : ∃ w, g.link j z w ∧
      ∀ x ∈ g.cell (j+1) w, g.T < Int.fract (-g.s j*x) := by
    have cap : 2*|g.s j| < g.e*g.s (j+1) := by
      rw [abs_of_pos (g.sp j)]
      linarith [g.jump j,g.sp j]
    obtain ⟨w,good,safe⟩ := g.refine_point (v := g.s j) (η := g.e)
      (n := j) (m := z) (g.at_left (g.sp j) z) cap
    refine ⟨w,good,fun x hx => ?_⟩
    have low := (g.scaled (g.sp j) (good hx)).1
    have high := (abs_lt.mp (safe x hx)).2
    rw [g.left_eq (g.sp j) z] at high
    apply g.miss (z := -z-1)
    · push_cast
      linarith [g.a_small,g.e_lt,g.margin,g.dp]
    · push_cast
      linarith [g.ap]
  choose f hf using g.one N
  choose t ht ok using last
  exact ⟨⟨N,j,lt,f,t,hf,ht⟩, le_rfl, fun _ z _ => ok z⟩

namespace Scene
variable {k : ℕ} {U : Set ℝ}
section
variable {o : ℕ} (g : Scene k U o)

theorem sign : ∃ c : ℝ, |c| = 1 ∧ ∀ x ∈ g.cell 0 g.root, c*x = |x| := by
  by_cases neg : g.hi 0 g.root ≤ 0
  · exact ⟨-1,by norm_num,fun x hx => by
      rw [abs_of_nonpos (hx.2.trans neg), neg_one_mul]⟩
  have pos : 0 < g.lo 0 g.root := by
    by_contra! le
    have mem : (0:ℝ) ∈ g.cell 0 g.root := ⟨le,le_of_not_ge neg⟩
    simpa using g.abs_pos mem
  exact ⟨1,abs_one,fun x hx => by rw [one_mul, abs_of_pos (pos.trans_le hx.1)]⟩

def Opposes (P : g.toGrid.Restriction) (v : ℝ) : Prop :=
  ∃ u : ℝ, g.Rejects P u ∧ ∀ x ∈ g.cell 0 g.root, g.T < Int.fract (u*x) →
      |x| ≤ Int.fract (v * -x)

theorem shifted {v c : ℝ} (hc : ∀ x ∈ g.cell 0 g.root, c*x = |x|)
    {P : g.toGrid.Restriction} (bad : g.Rejects P (v+c)) : g.Opposes P v := by
  refine ⟨v+c,bad,fun x hx more => le_of_not_gt fun h => ?_⟩
  rw [add_mul, hc x hx] at more
  exact more.not_ge ((reflected_arc ((g.abs_lt hx).trans g.t1) h).trans (g.abs_lt hx).le)

end
variable (g : Scene k U)

theorem oppose_word (v : boundedWords k) (N : ℕ) :
    ∃ P : g.toGrid.Restriction, N ≤ P.early ∧ ∃ i, g.Opposes P (v.val i) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (g.d*g.s (N+1)+1)
  obtain ⟨i,hi,hit⟩ := hit_or_far g.ha g.hk v.property C (C+Q g.A k (g.N+N))
  have big : C+Q g.A k (g.N+N) ≤ v.val i := hi.trans (v.property.2.1.id_le i)
  rcases hit with ⟨j,eq⟩ | far
  · have cp : 0 < C := Nat.cast_pos (α := ℝ) |>.mp
      ((by linarith [mul_pos g.dp (g.sp (N+1))] : (0:ℝ) < g.d*g.s (N+1)+1).trans hC)
    have lt : g.N+N < j := (Q_strict g.ha g.hk).lt_iff_lt.mp (by omega)
    let n := j-g.N
    have m : (v.val i:ℝ) = g.s n := by
      rw [eq,g.freq,Nat.add_zero,show g.N+n = j by unfold n; omega]
    obtain ⟨P,p,h⟩ := g.reflected_hit n N (by unfold n; omega)
    refine ⟨P,p,i, -g.s n,h,fun x hx good => ?_⟩
    rw [m,mul_neg,← neg_mul]
    exact (g.abs_lt hx).le.trans good.le
  obtain ⟨c,abs,sgn⟩ := g.sign
  obtain ⟨cl,ch⟩ := abs_le.mp abs.le
  have low : g.d*g.s (N+1) ≤ (v.val i:ℝ)+c := by
    linarith [show (C:ℝ) ≤ v.val i by exact_mod_cast (show C ≤ v.val i by omega)]
  have dist (j) : g.d*g.s N ≤ |(v.val i:ℝ)+c-g.s j| := by
    have cmp := mul_le_mul_of_nonneg_left (g.inc.monotone (Nat.le_succ N)) g.dp.le
    have z := far (g.N+j)
    unfold Near at z
    rw [g.freq j,Nat.add_zero]
    rcases (not_and_or.mp z) with lt|lt
    · have bd : (v.val i:ℝ)+C < Q g.A k (g.N+j) := by exact_mod_cast (lt_of_not_ge lt)
      linarith [neg_le_abs ((v.val i:ℝ)+c-Q g.A k (g.N+j))]
    · have bd : (Q g.A k (g.N+j):ℝ)+C < v.val i := by exact_mod_cast (lt_of_not_ge lt)
      linarith [le_abs_self ((v.val i:ℝ)+c-Q g.A k (g.N+j))]
  obtain ⟨P,after,reject⟩ := g.exclude N low dist
  exact ⟨P,after,i,g.shifted sgn reject⟩

end Scene
end SpecialNumbers.Layers
end
