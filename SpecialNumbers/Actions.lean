module

public import SpecialNumbers.Switch
public import SpecialNumbers.Streams

/-!
# One rule with two input bits

The first bit can remove the next unrestricted word. The second can
remove the next lower-order word. With neither bit set the next child
enforces the geometric symbol. The two lists advance independently.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set Streams

def counter (x : Bits) : ℕ → ℕ
  | 0 => 0
  | i+1 => counter x i + if x i then 1 else 0

theorem counter_same {x y : Bits} {n : ℕ} (h : ∀ i < n, y i = x i) :
    counter y n = counter x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [counter, counter, ih (fun i l => h i (by omega)), h n (by omega)]

theorem counter_reaches {x : Bits} (inf : ¬ FiniteOnes x) (j : ℕ) :
    ∃ i, x i = true ∧ counter x i = j := by
  have next (N : ℕ) : ∃ i, N ≤ i ∧ x i = true := by
    by_contra! h
    exact inf ⟨N, fun i le => by simpa using h i le⟩
  have final (j N : ℕ) (hN : counter x N = j) : ∃ i, x i = true ∧ counter x i = j := by
    obtain ⟨lo,hit⟩ := Nat.find_spec (next N)
    refine ⟨_, hit, ?_⟩
    have h (i : ℕ) (l : N ≤ i) (u : i ≤ Nat.find (next N)) : counter x i = j := by
      induction i, l using Nat.le_induction with
      | base => exact hN
      | succ n le ih =>
        have off : x n ≠ true := fun e => Nat.find_min (next N) u ⟨le,e⟩
        rw [counter, ih (by omega), ite_eq_right off, Nat.add_zero]
    exact h _ lo le_rfl
  induction j with
  | zero => exact final 0 0 rfl
  | succ j ih =>
    obtain ⟨n,on,e⟩ := ih
    apply final (j+1) (n+1)
    simp [counter,on,e]

variable {k : ℕ} {U : Set ℝ}

def Eliminates (g : Grid) (P : Cell) (v : ℕ → ℕ) : Prop :=
  ∃ i, ∀ x ∈ g.body P, g.T < Int.fract ((v i:ℝ)*x)

structure Action (g : Scene k U) (P R : Cell) (v w : ℕ → ℕ) (a b : Bool) : Prop where
  deeper : P.level < R.level
  sub : g.body R ⊆ g.body P
  first : a = true → Eliminates g.toGrid R v
  stay : a = false → g.Chain P R
  second : b = true → Eliminates g.toGrid R w
  geom : a = false → b = false → R.level = P.level+1 ∧
    ∀ x ∈ g.body R, Int.fract ((g.V P.level:ℝ)*x) ≤ g.a+g.w

theorem action (g : Scene k U) (P : Cell) (v : words) (w : boundedWords (k-1))
    (a b : Bool) : ∃ R, Action g P R v w a b := by
  have fst : ∃ Q, P.level ≤ Q.level ∧ g.body Q ⊆ g.body P ∧
      (a = true → Eliminates g.toGrid Q v) ∧ (a = false → Q = P) := by
    cases a with
    | false => exact ⟨P,le_rfl,Subset.rfl,by simp⟩
    | true =>
      obtain ⟨R,d,s,h⟩ := g.skip P v
      exact ⟨R,d.le,s,fun _ => h,by simp⟩
  obtain ⟨Q,le,sub,kill,same⟩ := fst
  have snd : ∃ R, Q.level < R.level ∧ g.Chain Q R ∧
      (b = true → Eliminates g.toGrid R w) ∧
      (b = false → R.level = Q.level+1 ∧
        ∀ x ∈ g.body R, Int.fract ((g.V Q.level:ℝ)*x) ≤ g.a+g.w) := by
    cases b with
    | false =>
      obtain ⟨R,eq,r,h⟩ := g.geometric Q
      exact ⟨R,by omega,r,by simp,fun _ => ⟨eq,h⟩⟩
    | true =>
      obtain ⟨R,lt,r,h⟩ := g.discard_lower Q w
      exact ⟨R,lt,r,fun _ => h,by simp⟩
  obtain ⟨R,d,r,h,geom⟩ := snd
  refine ⟨R,le.trans_lt d,r.sub.trans sub,fun on => ?_,
    fun off => (same off) ▸ r,h,fun off idle => ?_⟩
  · obtain ⟨i,hi⟩ := kill on
    exact ⟨i,fun x hx => hi x (r.sub hx)⟩
  · rw [← same off]
    exact geom idle

end SpecialNumbers.Layers
end
