module

public import SpecialNumbers.Arcs
public import SpecialNumbers.Lattice
public import SpecialNumbers.Selection

/-!
# Order bounds for the values

For every outer slope and every order bound, the real and integer
versions agree. The bound can be read off a permanent code. In
particular order one is exactly the union over integral ratios ≥ 2.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Fast Finset

def AtMost (k : ℕ) (r : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
    ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ ∃ a, FullLaw (fun i => beatty r (f i)) d a

variable {k : ℕ} {r : ℝ}

theorem AtMost.special (h : AtMost k r) : Special r := by
  obtain ⟨f, pos, mono, d, _, _, a, h⟩ := h
  exact ⟨f, pos, mono, ⟨d,a⟩, h⟩

theorem Ratio.atMost {b : ℕ} (h : Ratio b r) (hk : 0 < k) : AtMost k r := by
  obtain ⟨f, pos, mono, eq⟩ := h
  refine ⟨f, pos, mono, 1, by decide, hk, fun _ => b, fun i => ?_⟩
  simp [beatty, eq]

theorem atMost_iff_integer (hr : 1 < |r|) :
    AtMost k r ↔
    ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ ∃ a : Fin d → ℤ, ∀ i,
        ⌊(f (i+d) : ℝ) * r⌋ = ∑ j : Fin d, a j * ⌊(f (i+j.val) : ℝ) * r⌋ := by
  constructor
  · rintro ⟨f, pos, mono, d, _, le, a, h⟩
    obtain ⟨E, ed, sol⟩ := Lattice.preserve_order ⟨d, a⟩
    have he := sol (fun n => ⌊(f n : ℝ)*r⌋) h
    refine ⟨f, pos, mono, E.order, ?_, ed.trans le, E.coeffs, he⟩
    by_contra! sm
    have h0 := he 0
    have z : E.order = 0 := by omega
    have empty : IsEmpty (Fin E.order) := by rw [z]; infer_instance
    have ee : ⌊(f 0:ℝ)*r⌋ = 0 := by
      rw [Finset.sum_of_isEmpty, z, Nat.add_zero] at h0
      exact h0
    have bad := (pos 0).trans_le ((mag_strict hr).id_le (f 0))
    simp [magnitude, ee] at bad
  · rintro ⟨f, pos, mono, d, hd, le, a, h⟩
    refine ⟨f, pos, mono, d, hd, le, fun j => a j, fun i => ?_⟩
    simp only [beatty, h i, Int.cast_sum, Int.cast_mul]

theorem order_one_iff (hr : 1 < |r|) : AtMost 1 r ↔ ∃ b, 1 < b ∧ Ratio b r := by
  constructor
  · intro h
    obtain ⟨f, pos, mono, d, hd, le, a, law⟩ := (atMost_iff_integer hr).mp h
    obtain rfl : d = 1 := by omega
    have eq (i : ℕ) : ⌊(f (i+1):ℝ)*r⌋ = a 0 * ⌊(f i:ℝ)*r⌋ := by simpa using law i
    have step : (magnitude r (f 1):ℝ) = a 0 * (magnitude r (f 0):ℝ) := by
      rw [magnitude_eq, magnitude_eq, beatty, beatty, eq 0, Int.cast_mul]
      ring
    have mp : (0:ℝ) < magnitude r (f 0) :=
      Nat.cast_pos.mpr ((pos 0).trans_le ((mag_strict hr).id_le (f 0)))
    have lt : (magnitude r (f 0):ℝ) < magnitude r (f 1) :=
      Nat.cast_lt.mpr (mag_strict hr (mono (by decide)))
    have big : (1:ℝ) < a 0 := lt_of_mul_lt_mul_right (by rw [one_mul, ← step]; exact lt) mp.le
    have bi : (1:ℤ) < a 0 := by exact_mod_cast big
    refine ⟨(a 0).toNat, by omega, f, pos, mono, ?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ a 0)]
    exact eq
  · rintro ⟨b, _, h⟩
    exact h.atMost (by decide)

theorem Fast.FullLaw.times {u : ℕ → ℝ} {d : ℕ} {a : Fin d → ℝ}
    (law : FullLaw u d a) (c : ℝ) : FullLaw (fun n => c * u n) d a := by
  intro i
  dsimp only
  rw [law, Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

def boundedWords (k : ℕ) : Set (ℕ → ℕ) := {q | (∀ i, 0 < q i) ∧ StrictMono q ∧
    ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ ∃ a, FullLaw (realOf q) d a}

theorem atMost_iff_words (hr : 1 < |r|) :
    AtMost k r ↔ ∃ q ∈ boundedWords k, r ∈ piece q := by
  constructor
  · rintro ⟨f, pos, mono, d, hd, le, a, h⟩
    have mm := mag_strict hr
    refine ⟨magnitude r ∘ f, ⟨fun i => (pos i).trans_le (mm.id_le _),
      mm.comp mono, d, hd, le, a, ?_⟩, member_piece.mpr fun i => Or.inr
        ⟨f i, mem_Icc.mpr ⟨pos i, mm.id_le _⟩, mag_bounds r (f i)⟩⟩
    have ee : realOf (magnitude r ∘ f) = fun i => direction r * beatty r (f i) :=
      funext fun i => magnitude_eq _ _
    rw [ee]
    exact h.times (direction r)
  · rintro ⟨q, ⟨_, mq, d, hd, le, a, law⟩, p⟩
    by_contra bad
    choose f pos val using fun i => realize_window ((member_piece.mp p i).resolve_left hr.not_ge)
      (fun _ hm _ he => bad ((ratio_of_multiple (b := 2) (by decide) hm he).atMost (hd.trans_le le)))
    apply bad
    refine ⟨f, pos, indices_increase hr val mq, d, hd, le, a, ?_⟩
    have e : (fun i => beatty r (f i)) = fun i => direction r * realOf q i := funext val
    rw [e]
    exact law.times _

theorem atMost_iff_code (hr : 1 < |r|) :
    AtMost k r ↔ ∃ j, Codes.width j ≤ k ∧ Codes.Works r j := by
  rw [atMost_iff_words hr]
  constructor
  · rintro ⟨q, ⟨pos, mono, d, _, le, a, law⟩, p⟩
    obtain ⟨m, md, mp, det, c, cm⟩ := invertible_bounded law (Nat.cast_pos.mpr (pos 0))
    obtain ⟨hw, _, works⟩ := Codes.encode pos mono (member_piece.mp p) mp det cm
    exact ⟨_, hw.le.trans (md.trans le), works⟩
  · rintro ⟨j, le, works⟩
    obtain ⟨pos, mono, win, _⟩ := Codes.decoded works
    exact ⟨Codes.word j, ⟨pos, mono, _, works.law.1, le, works.law.2⟩, member_piece.mpr win⟩

end SpecialNumbers
end
