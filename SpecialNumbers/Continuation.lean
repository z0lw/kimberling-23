module

public import SpecialNumbers.Answer
public import SpecialNumbers.Completeness
public import SpecialNumbers.SignPairs

/-!
# No finite precision determines the answer in the outer region

At every fixed precision, including at a dyadic endpoint, the sign
and all observed digits can be retained while realizing both answers
on Liouville numbers or any permissible pair of finite least orders.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Streams Set

def Agrees (r : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  signBit t = signBit r ∧ ∀ i ≤ n, ⌊|t| * 2^i⌋ = ⌊|r| * 2^i⌋

theorem Agrees.history {r t : ℝ} {n : ℕ} (a : Agrees r n t) :
    ∀ i ≤ n, Codes.selected t i = Codes.selected r i := by
  intro i hi
  simp only [Codes.selected, a.1, a.2 i hi]

/-- Move outwards from r, even if r lies on the grid. -/
theorem prefix_room {r : ℝ} (hr : 1 < |r|) (n : ℕ) :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      (∀ t ∈ U, 1 < |t|) ∧ ∀ t ∈ U, Agrees r n t := by
  obtain ⟨l,h⟩ := enclose |r| n
  have aux : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      ∀ t ∈ U, signBit t = signBit r ∧ |r| < |t| ∧ |t| < upper |r| n := by
    by_cases neg : r < 0
    · refine ⟨Ioo (-upper |r| n) r, isOpen_Ioo, nonempty_Ioo.mpr ?_, ?_⟩
      · rw [abs_of_neg neg] at h ⊢
        linarith
      · intro t ht
        have tn := ht.2.trans neg
        refine ⟨by simp [signBit,tn,neg], ?_⟩
        rw [abs_of_neg tn]
        exact ⟨by rw [abs_of_neg neg]; exact neg_lt_neg ht.2, neg_lt.mp ht.1⟩
    · have pos := le_of_not_gt neg
      refine ⟨Ioo r (upper |r| n), isOpen_Ioo, nonempty_Ioo.mpr ((le_abs_self r).trans_lt h), ?_⟩
      intro t ht
      have tp := pos.trans ht.1.le
      exact ⟨by simp [signBit,neg,not_lt.mpr tp], by rw [abs_of_nonneg pos,abs_of_nonneg tp]; exact ht.1,
        by rw [abs_of_nonneg tp]; exact ht.2⟩
  obtain ⟨U,ho,hn,e⟩ := aux
  refine ⟨U,ho,hn,fun t ht => hr.trans (e t ht).2.1,fun t ht => ?_⟩
  obtain ⟨s,a,b⟩ := e t ht
  have p : 0 < (2:ℝ)^n := by positivity
  have eq : ⌊|t| * 2^n⌋ = ⌊|r| * 2^n⌋ :=
    Int.floor_eq_iff.mpr ⟨(div_le_iff₀ p).mp (l.trans a.le),(lt_div_iff₀ p).mp b⟩
  have eqs : digits t n = digits r n := by rw [← unpack_digits, eq, unpack_digits]
  exact ⟨s,fun i hi => congrFun eqs ⟨i,by omega⟩⟩

theorem same_prefix_opposite_answers {r : ℝ} (hr : 1 < |r|) (n : ℕ) :
    ∃ y z, Agrees r n y ∧ Agrees r n z ∧ Liouville y ∧ Liouville z ∧
      Special y ∧ ¬ Special z := by
  obtain ⟨U,ho,hn,hu,agree⟩ := prefix_room hr n
  let x : Bits := fun _ => false
  obtain ⟨f,_,hf,lf,ef⟩ := liouville_complete ho hn hu (fun _ => univ) (fun _ => isClosed_univ)
  obtain ⟨g,_,hg,lg,eg⟩ := liouville_complete ho hn hu (fun _ => ∅) (fun _ => isClosed_empty)
  exact ⟨f x,g x,agree _ (hf x),agree _ (hg x),lf x,lg x,(ef x).mpr (by simp),
    fun yes => by simpa using (eg x).mp yes⟩

theorem same_prefix_orders {r : ℝ} (hr : 1 < |r|) (n k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (∃ t, Agrees r n t ∧ 1 < |t| ∧ ExactOrder k t ∧ ExactOrder l (-t)) ↔
      k ≤ l+1 ∧ l ≤ k+1 := by
  constructor
  · rintro ⟨_,_,_,h,g⟩
    exact pair_constraints h g
  intro h
  obtain ⟨U,ho,hn,hu,agree⟩ := prefix_room hr n
  obtain ⟨t,ht,a,b⟩ := (sign_pair_iff k l hk hl ho hn hu).mpr h
  exact ⟨t,agree _ ht,hu t ht,a,b⟩

end SpecialNumbers
end
