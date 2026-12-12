module

public import SpecialNumbers.Actions

/-!
# What a pair of streams forces at the limit

Infinitely many first bits exclude every word. Finitely many first bits
leave a full reference tail. Infinitely many second bits exclude every
smaller order, and two eventually zero streams give a geometric tail.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set Streams Filter

variable {k : ℕ} {U : Set ℝ} {g : Scene k U}

structure Driver (g : Scene k U) where
  full : ℕ → words
  lower : ℕ → boundedWords (k-1)
  all_full : Function.Surjective full
  all_lower : Function.Surjective lower
  step : Cell → ℕ → ℕ → Bool → Bool → Cell
  ok : ∀ P i j a b, Action g P (step P i j a b) (full i) (lower j) a b

theorem driver (g : Scene k U) (hk : 1 < k) : Nonempty (Driver g) := by
  obtain ⟨f,hf⟩ := full_list
  obtain ⟨l,hl⟩ := low_list hk
  choose step ok using fun P i j => action g P (f i) (l j)
  exact ⟨⟨f,l,hf,hl,step,ok⟩⟩

namespace Driver
variable (D : Driver g) (x y : Bits)

def path : ℕ → Cell
  | 0 => ⟨0,g.root⟩
  | n+1 => D.step (path n) (counter x n) (counter y n) (x n) (y n)

theorem play (n : ℕ) : Action g (D.path x y n) (D.path x y (n+1))
    (D.full (counter x n)) (D.lower (counter y n)) (x n) (y n) :=
  D.ok _ _ _ _ _

theorem inc : StrictMono (fun n => (D.path x y n).level) :=
  strictMono_nat_of_lt_succ fun n => (D.play x y n).deeper

theorem limit : ∃ t, ∀ i, t ∈ g.body (D.path x y i) := by
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => g.body (D.path x y n)) (fun i => (D.play x y i).sub)
    (fun n => ⟨_,g.at_left (g.sp _) _⟩) isCompact_Icc (fun _ => isClosed_Icc)
  exact ⟨t, mem_iInter.mp ht⟩

theorem same {x y x' y' : Bits} {n : ℕ} (hx : ∀ i < n, x' i = x i)
    (hy : ∀ i < n, y' i = y i) : D.path x' y' n = D.path x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have x0 := fun i (h : i < n) => hx i (by omega)
    have y0 := fun i (h : i < n) => hy i (by omega)
    rw [path,path,ih x0 y0,counter_same x0,counter_same y0,hx n (by omega),hy n (by omega)]

variable {t : ℝ} (hit : ∀ i, t ∈ g.body (D.path x y i))

include hit

theorem outside_all (inf : ¬ FiniteOnes x) : ¬ Special (slope t) := by
  apply g.avoid (hit 0)
  intro v hv
  obtain ⟨j,eq⟩ := D.all_full ⟨v,hv⟩
  obtain ⟨i,on,e⟩ := counter_reaches inf j
  have elim := (D.play x y i).first on
  rw [e,eq] at elim
  obtain ⟨l,h⟩ := elim
  exact ⟨l,h _ (hit (i+1))⟩

theorem outside_lower (inf : ¬ FiniteOnes y) : ¬ AtMost (k-1) (slope t) := by
  apply g.lower (hit 0)
  intro v hv
  obtain ⟨j,eq⟩ := D.all_lower ⟨v,hv⟩
  obtain ⟨i,on,e⟩ := counter_reaches inf j
  have elim := (D.play x y i).second on
  rw [e,eq] at elim
  obtain ⟨l,h⟩ := elim
  exact ⟨l,h _ (hit (i+1))⟩

theorem inside_upper (fin : FiniteOnes x) : AtMost k (slope t) := by
  obtain ⟨N,off⟩ := fin
  let h (i) := (D.path x y i).level
  apply g.upper (hit 0) (l := h N)
  intro n hn
  have exists_later : ∃ i, n < h i :=
    ⟨n+1,(Nat.lt_succ_self _).trans_le ((D.inc x y).id_le (n+1))⟩
  let j := Nat.find exists_later
  have after : n < h j := Nat.find_spec exists_later
  have nj : N < j := (D.inc x y).lt_iff_lt.mp (hn.trans_lt after)
  have low : h (j-1) ≤ n :=
    not_lt.mp (Nat.find_min exists_later (show j-1 < j by omega))
  have high : n ≤ h (j-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact after.le
  have chain := (D.play x y (j-1)).stay (off _ (by omega))
  obtain ⟨m,sub⟩ := chain.all n low high
  exact ⟨m,sub (hit _)⟩

theorem geometric_tail (fx : FiniteOnes x) (fy : FiniteOnes y) : Ratio g.B (slope t) := by
  obtain ⟨X,hx⟩ := fx
  obtain ⟨Y,hy⟩ := fy
  let N := max X Y
  have good (i) := (D.play x y (N+i)).geom (hx _ (by unfold N; omega)) (hy _ (by unfold N; omega))
  have steps (i : ℕ) : (D.path x y (N+i)).level = (D.path x y N).level+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, (good i).1, ih, Nat.add_assoc]
  apply g.order_one (hit 0) (D.path x y N).level
  intro i
  rw [← steps i]
  exact (good i).2 _ (hit _)

end Driver
end SpecialNumbers.Layers
end
