module

public import SpecialNumbers.Branching

/-!
# Positive and negative tests on a limiting point

A reference tail supplies the upper bound. A single strictly forbidden
phase for each word on the lower-order list supplies the other direction.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Fast

def ExactOrder (k : ℕ) (r : ℝ) : Prop := AtMost k r ∧ ¬ AtMost (k-1) r

namespace Layers
variable {k : ℕ} {U : Set ℝ} {x : ℝ}

theorem sub_words : boundedWords k ⊆ words := by
  rintro q ⟨a,b,d,_,_,c,h⟩
  exact ⟨a,b,⟨d,c⟩,h⟩

theorem low_list (hk : 1 < k) :
    ∃ f : ℕ → boundedWords (k-1), Function.Surjective f := by
  have nonempty : (boundedWords (k-1)).Nonempty := by
    refine ⟨fun n => 2^n, fun _ => by positivity, pow_right_strictMono₀ (by decide),
      1, by decide, by omega, fun _ => 2, fun n => ?_⟩
    simp [realOf, pow_succ, mul_comm]
  exact Set.Countable.exists_surjective nonempty (words_countable.mono sub_words)

theorem full_list : ∃ f : ℕ → words, Function.Surjective f := by
  obtain ⟨f,_⟩ := low_list (k := 2) (by decide)
  exact Set.Countable.exists_surjective ⟨_,sub_words (f 0).property⟩ words_countable

theorem from_order (hr : 1 < |slope x|) (h : AtMost k (slope x)) :
    ∃ v ∈ boundedWords k, ∀ i, Int.fract ((v i:ℝ)*x) < |x| := by
  let r := slope x
  obtain ⟨f, pos, mono, d, hd, le, c, h⟩ := h
  have mm := mag_strict hr
  let v := magnitude r ∘ f
  have hp (i) : 0 < v i := (pos i).trans_le (mm.id_le _)
  refine ⟨v, ⟨hp, mm.comp mono, d, hd, le, c, ?_⟩, fun i => ?_⟩
  · have e : realOf v = fun i => direction r * beatty r (f i) := funext fun _ => magnitude_eq _ _
    rw [e]
    exact h.times _
  · have hit := (occurs_iff_arc hr (hp i)).mp ⟨f i, pos i, signed_value r _⟩
    simpa [slope] using hit

theorem from_special (hr : 1 < |slope x|) (h : Special (slope x)) :
    ∃ v ∈ words, ∀ i, Int.fract ((v i:ℝ)*x) < |x| := by
  obtain ⟨j, hj⟩ := Codes.permanent h
  obtain ⟨v,hv,ok⟩ := from_order hr ((atMost_iff_code hr).mpr ⟨j,le_rfl,hj⟩)
  exact ⟨v,sub_words hv,ok⟩

namespace Scene
section
variable {o : ℕ} (g : Scene k U o)

theorem mem (hx : x ∈ g.cell 0 g.root) : slope x ∈ U := (g.inside x hx).1

theorem outer (hx : x ∈ g.cell 0 g.root) : 1 < |slope x| :=
  g.outside _ (g.mem hx)

theorem abs_lt (hx : x ∈ g.cell 0 g.root) : |x| < g.T := (g.inside x hx).2.2

theorem abs_pos (hx : x ∈ g.cell 0 g.root) : 0 < |x| :=
  (add_pos g.ap g.wp).trans (g.inside x hx).2.1

end
variable (g : Scene k U)

theorem upper (hx : x ∈ g.cell 0 g.root) {l : ℕ}
    (tail : ∀ n ≥ l, ∃ z, x ∈ g.cell n z) : AtMost k (slope x) := by
  apply Q_witness (g.outer hx) g.ha g.hk (g.N+l)
  intro i hi
  let j := i-g.N
  have hj : l ≤ j := by unfold j; omega
  have e : g.N+j = i := by unfold j; omega
  obtain ⟨z,hz⟩ := tail j hj
  have good := (g.arc (g.sp _) hz).2.trans_lt (g.inside x hx).2.1
  rw [g.freq, e] at good
  simpa [slope] using good

theorem lower (hx : x ∈ g.cell 0 g.root)
    (kill : ∀ v ∈ boundedWords (k-1), ∃ i, g.T < Int.fract ((v i:ℝ)*x)) :
    ¬ AtMost (k-1) (slope x) := by
  intro h
  obtain ⟨v,hv,hit⟩ := from_order (g.outer hx) h
  obtain ⟨i,hi⟩ := kill v hv
  exact hi.not_ge ((hit i).trans (g.abs_lt hx)).le

theorem avoid (hx : x ∈ g.cell 0 g.root)
    (kill : ∀ v ∈ words, ∃ i, g.T < Int.fract ((v i:ℝ)*x)) :
    ¬ Special (slope x) := by
  intro h
  obtain ⟨v,hv,hit⟩ := from_special (g.outer hx) h
  obtain ⟨i,hi⟩ := kill v hv
  exact hi.not_ge ((hit i).trans (g.abs_lt hx)).le

theorem plan (v : boundedWords (k-1)) (N : ℕ) :
    ∃ P : g.toGrid.Restriction, N ≤ P.early ∧ ∃ i, g.Rejects P (v.val i) :=
  g.exclude_word g.ha (fun j => ⟨g.N+j,g.freq j⟩) N v.property

end Scene
end Layers
end SpecialNumbers
end
