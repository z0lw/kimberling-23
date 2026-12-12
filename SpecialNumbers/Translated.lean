module

public import SpecialNumbers.Opposite

/-!
# Translated reference words

Use S_n = Q_n + 2. At the same indices both signs then have order
at most k+1. For every word v of order at most k, exclude a term of
each of v−1, v and v+1 from the positive-magnitude test in coordinate x.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Scene
open Set Grid
variable {k : ℕ} {U : Set ℝ} (g : Scene k U 2)

theorem twins_upper {x : ℝ} (hx : x ∈ g.cell 0 g.root)
    (hits : ∀ n, ∃ m, x ∈ g.cell n m) :
    AtMost (k+1) (slope x) ∧ AtMost (k+1) (-slope x) := by
  let r := slope x
  let q (n : ℕ) := Q g.A k (g.N+n)+2
  have hp (n) : 0 < q n := by unfold q; omega
  have mono : StrictMono q :=
    fun _ _ h => Nat.add_lt_add_right (Q_strict g.ha g.hk (Nat.add_lt_add_left h _)) _
  have hit (n) : Int.fract (-(q n:ℝ) * r⁻¹) < |r⁻¹| := by
    obtain ⟨m,hm⟩ := hits n
    have good := (g.arc (g.sp _) hm).2.trans_lt (g.inside x hx).2.1
    rw [g.freq] at good
    simpa only [r,slope,q,inv_inv,neg_mul_neg,abs_neg] using good
  choose f pos val using fun n =>
    (occurs_iff_arc (g.outer hx) (hp n)).mpr (hit n)
  have inc := indices_increase (g.outer hx) val mono
  obtain ⟨_,law⟩ := Q_law g.ha k
  have aff (t a b : ℝ)
      (eq : ∀ i, beatty t (f i) = a * Q g.A k (g.N+i) + b) : AtMost (k+1) t := by
    obtain ⟨c, hc⟩ := (law g.N).affine a b
    exact ⟨f,pos,inc,k+1,by omega,le_rfl,c,by rw [funext eq]; exact hc⟩
  constructor
  · apply aff r (direction r) (2*direction r)
    intro i
    rw [val]
    change direction r * ((Q g.A k (g.N+i)+2:ℕ):ℝ) = _
    push_cast
    ring
  · by_cases rat : ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (m:ℝ)*r = z
    · obtain ⟨m,mp,z,eq⟩ := rat
      exact (ratio_of_multiple (r := -r) (b := 2) (z := -z) (by decide) mp
        (by push_cast; rw [mul_neg,eq])).atMost (by omega)
    apply aff (-r) (-direction r) (-2*direction r-1)
    intro i
    rw [beatty_neg rat (pos i),val]
    change -1 * (direction r * ((Q g.A k (g.N+i)+2:ℕ):ℝ)) + -1 = _
    push_cast
    ring

def Blocks (P : g.toGrid.Restriction) (v : ℝ) : Prop :=
  ∀ {H M : ℕ} (T : g.toGrid.Tree H M), Complies T P → ∀ (y : ℕ → Fin M) (x : ℝ),
    (∀ n, x ∈ g.cell n (T.follow g.root y n)) → g.T < Int.fract (v*x)

theorem blocks_of_rejects {P : g.toGrid.Restriction} {v : ℝ}
    (h : g.Rejects P v) : g.Blocks P v :=
  fun T ok _ _ path => T.excluded ok h path

theorem direct_block {N n : ℕ} (lt : N < n) {v : ℝ}
    (each : ∀ z, g.cell n z ⊆ g.cell 0 g.root → g.Discard n z v) :
    ∃ P : g.toGrid.Restriction, N ≤ P.early ∧ g.Blocks P v := by
  have out (z) : ∃ w, g.link n z w ∧
      (g.cell n z ⊆ g.cell 0 g.root → ∀ x ∈ g.cell (n+1) w, g.T < Int.fract (v*x)) := by
    by_cases sub : g.cell n z ⊆ g.cell 0 g.root
    · obtain ⟨w,hw,good⟩ := each z sub
      exact ⟨w,hw,fun _ => good⟩
    · obtain ⟨w,hw⟩ := g.one n z
      exact ⟨w,hw,fun h => (sub h).elim⟩
  choose first hfirst using g.one N
  choose last hlast good using out
  let R : g.toGrid.Restriction := ⟨N,n,lt,first,last,hfirst,hlast⟩
  refine ⟨R,le_rfl,fun T ok y x path => ?_⟩
  have sub : g.cell n (T.follow g.root y n) ⊆ g.cell 0 g.root := T.nested g.root y (Nat.zero_le n)
  apply good _ sub
  have e (z d) : T.step n z d = last z := ok.2 z d
  have h := path (n+1)
  rwa [Tree.follow,e] at h

theorem exact_block {N n : ℕ} (lt : N < n) (j : Fin 3) {v : ℝ}
    (vp : 0 < v) (eq : v = g.s n - (j.val+1:ℝ)) :
    ∃ P : g.toGrid.Restriction, N ≤ P.early ∧ g.Blocks P v := by
  obtain ⟨h,off⟩ := g.safe j
  apply g.direct_block lt
  intro z sub
  have left := (off _ (sub (g.at_left (g.sp n) z))).2
  have right := (off _ (sub (g.at_right (g.sp n) z))).1
  apply g.cross vp (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) (h := z+h)
  · unfold lo
    rw [eq,sub_mul,g.left_eq (g.sp n), Int.cast_add]
    linarith [g.ap]
  · unfold hi
    rw [eq,sub_mul,g.right_eq (g.sp n), Int.cast_add]
    have ew : g.w = g.T-3*g.a := rfl
    linarith

theorem translated_plan (v : boundedWords k) (j : Fin 3) (N : ℕ) :
    ∃ P : g.toGrid.Restriction, N ≤ P.early ∧ ∃ i, g.Blocks P ((v.val i:ℝ)+(1-j.val)) := by
  let c : ℝ := 1 - j.val
  have cl : -1 ≤ c := by
    have a : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    unfold c
    linarith
  have ch : c ≤ 1 := sub_le_self _ (Nat.cast_nonneg _)
  obtain ⟨C,hC⟩ := exists_nat_gt (g.d*g.s (N+1)+4)
  obtain ⟨i,hi,hit⟩ := hit_or_far g.ha g.hk v.property C (C+Q g.A k (g.N+N))
  have big : C+Q g.A k (g.N+N) ≤ v.val i := hi.trans (v.property.2.1.id_le i)
  have low : g.d*g.s (N+1) ≤ (v.val i:ℝ)+c := by
    linarith [show (C:ℝ) ≤ v.val i by exact_mod_cast (show C ≤ v.val i by omega)]
  rcases hit with ⟨l,eq⟩ | far
  · have cp : 0 < C := Nat.cast_pos (α := ℝ) |>.mp
      ((by linarith [mul_pos g.dp (g.sp (N+1))] : (0:ℝ) < g.d*g.s (N+1)+4).trans hC)
    have lt : g.N+N < l := (Q_strict g.ha g.hk).lt_iff_lt.mp (by omega)
    let n := l-g.N
    have e : (v.val i:ℝ)+c = g.s n - (j.val+1:ℝ) := by
      rw [eq,g.freq,show g.N+n = l by unfold n; omega]
      push_cast
      unfold c
      ring
    obtain ⟨P,p,h⟩ := g.exact_block (by unfold n; omega : N < n) j
      ((mul_pos g.dp (g.sp _)).trans_le low) e
    exact ⟨P,p,i,h⟩
  have dist (m) : g.d*g.s N ≤ |(v.val i:ℝ)+c-g.s m| := by
    have cmp := mul_le_mul_of_nonneg_left (g.inc.monotone (Nat.le_succ N)) g.dp.le
    have z := far (g.N+m)
    unfold Near at z
    rw [g.freq m, Nat.cast_add, Nat.cast_ofNat]
    rcases (not_and_or.mp z) with lt|lt
    · have bd : (v.val i:ℝ)+C < Q g.A k (g.N+m) := by exact_mod_cast (lt_of_not_ge lt)
      linarith [neg_le_abs ((v.val i:ℝ)+c-((Q g.A k (g.N+m):ℝ)+2))]
    · have bd : (Q g.A k (g.N+m):ℝ)+C < v.val i := by exact_mod_cast (lt_of_not_ge lt)
      linarith [le_abs_self ((v.val i:ℝ)+c-((Q g.A k (g.N+m):ℝ)+2))]
  obtain ⟨P,after,reject⟩ := g.exclude N low dist
  exact ⟨P,after,i,g.blocks_of_rejects reject⟩

end SpecialNumbers.Layers.Scene
end
