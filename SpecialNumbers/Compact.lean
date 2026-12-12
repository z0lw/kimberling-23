module

public import SpecialNumbers.Hankel

/-!
# A finite test on a nested family of alphabets

The predicate P n a can be evaluated using n digits of the real input.
Different levels are allowed to have completely different accepting words.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Finset

/-- Only the first n+d entries of q are read. The bound q i ≤ B^(i+1)
    is redundant given the ratio bound and q 0 ≤ B, but makes finiteness explicit. -/
structure Pass (P : ℕ → ℕ → Prop) (B d n : ℕ) (q : ℕ → ℕ) : Prop where
  alphabet : ∀ i, i < n+d → 0 < q i ∧ q i ≤ B^(i+1) ∧ P n (q i)
  step : ∀ i, i+1 < n+d → q i < q (i+1) ∧ q (i+1) ≤ B * q i
  gram : Singular (fun i => (q i : ℝ)) d n

/-- A finite test at level n. A word can always be padded with zeros. -/
def Accepts (P : ℕ → ℕ → Prop) (B d n : ℕ) : Prop :=
  ∃ q, Pass P B d n q

private def cut (n : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ := if i < n then q i else 0

private theorem cut_gram {q : ℕ → ℕ} {d n m : ℕ} (h : n ≤ m)
    (g : Singular (fun i => (q i : ℝ)) d m) :
    Singular (fun i => (cut (n+d) q i : ℝ)) d n := by
  obtain ⟨a, ha, e⟩ := singular_iff.mp g
  refine singular_iff.mpr ⟨a, ha, fun i hi => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (e i (hi.trans_le h))
  simp only [cut, ite_eq_left (show i + j.val < n+d by omega)]

private def Word (P : ℕ → ℕ → Prop) (B d n : ℕ) :=
  {q : ℕ → ℕ // Pass P B d n q ∧ ∀ i, n+d ≤ i → q i = 0}

variable {P : ℕ → ℕ → Prop} {B d n m : ℕ}

private instance : Finite (Word P B d n) := by
  let code : Word P B d n → ((i : Fin (n+d)) → Fin (B^(i.val+1)+1)) :=
    fun w i => ⟨w.val i, Nat.lt_succ_of_le (w.property.1.alphabet i i.isLt).2.1⟩
  apply Finite.of_injective code
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i < n+d
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · rw [x.property.2 i (by omega), y.property.2 i (by omega)]

/-- Later levels can discard symbols, but cannot introduce new ones. -/
def Nested (P : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃n m⦄, n ≤ m → ∀ a, P m a → P n a

private def project (hp : Nested P) (h : n ≤ m) (q : ℕ → ℕ)
    (hq : Pass P B d m q) : Word P B d n := by
  refine ⟨cut (n+d) q, ⟨?_, ?_, cut_gram h hq.gram⟩, ?_⟩
  · intro i hi
    have ⟨pos, bd, sym⟩ := hq.alphabet i (by omega)
    simp only [cut, ite_eq_left hi]
    exact ⟨pos, bd, hp h _ sym⟩
  · intro i hi
    simp only [cut, ite_eq_left hi, ite_eq_left (show i < n+d by omega)]
    exact hq.step i (by omega)
  · intro i hi
    exact ite_eq_right (not_lt.mpr hi)

theorem Accepts.mono (hp : Nested P) (h : n ≤ m) (hx : Accepts P B d m) :
    Accepts P B d n := by
  obtain ⟨q, hq⟩ := hx
  exact ⟨_, (project hp h q hq).property.1⟩

private theorem path (hp : Nested P) (h : ∀ n, Accepts P B d n) :
    ∃ q, ∀ n, Pass P B d n q := by
  have inst : ∀ n, Nonempty (Word P B d n) := by
    intro n
    obtain ⟨q, hq⟩ := h n
    exact ⟨project hp le_rfl q hq⟩
  let π : {i j : ℕ} → i ≤ j → Word P B d j → Word P B d i :=
    fun hij w => project hp hij w.val w.property.1
  have refl : ∀ ⦃i⦄ (w : Word P B d i), π le_rfl w = w := by
    intro i w
    apply Subtype.ext
    funext k
    change cut (i+d) w.val k = w.val k
    by_cases hk : k < i+d
    · exact ite_eq_left hk
    · rw [show cut (i+d) w.val k = 0 from ite_eq_right hk, w.property.2 k (by omega)]
  have trans : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (w : Word P B d k),
      π hij (π hjk w) = π (hij.trans hjk) w := by
    intro i j k hij hjk w
    apply Subtype.ext
    funext t
    change cut (i+d) (cut (j+d) w.val) t = cut (i+d) w.val t
    by_cases ht : t < i+d
    · simp [cut, ht, show t < j+d by omega]
    · simp [cut, ht]
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π refl trans
    (fun _ _ => Set.toFinite _)
  let q := fun i => (f (i+1)).val i
  have agree : ∀ n i, i < n+d → q i = (f n).val i := by
    intro n i hi
    have compare : ∀ m, i < m+d → (f (n+i+1)).val i = (f m).val i ∨ n+i+1 < m := by
      intro m hm
      by_cases le : m ≤ n+i+1
      · left
        have e := congrArg (fun w : Word P B d m => w.val i) (hf le)
        change cut (m+d) (f (n+i+1)).val i = (f m).val i at e
        simpa [cut, hm] using e
      · exact Or.inr (by omega)
    exact ((compare (i+1) (by omega)).resolve_right (by omega)).symm.trans
      ((compare n hi).resolve_right (by omega))
  refine ⟨q, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro i hi
    rw [agree n i hi]
    exact (f n).property.1.alphabet i hi
  · intro i hi
    rw [agree n (i+1) hi, agree n i (by omega)]
    exact (f n).property.1.step i hi
  · obtain ⟨a, ha, e⟩ := singular_iff.mp (f n).property.1.gram
    refine singular_iff.mpr ⟨a, ha, fun i hi => ?_⟩
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (e i hi)
    rw [agree n (i+j.val) (by omega)]

/-- Positive increasing recurrent sequences have a finite upper ratio bound.
    This uses monotonicity, not any assumption on characteristic roots. -/
theorem bounded_ratios {q : ℕ → ℕ} (pos : ∀ i, 0 < q i) (mono : StrictMono q)
    (rec : Recurrent (fun i => (q i : ℝ))) :
    ∃ B : ℕ, q 0 ≤ B ∧ ∀ i, q (i+1) ≤ B * q i := by
  obtain ⟨E, sol⟩ := rec
  obtain ⟨C, hc⟩ := exists_nat_gt (∑ j, |E.coeffs j|)
  let B := max C (q E.order)
  have hb : q E.order ≤ B := le_max_right _ _
  refine ⟨B, (mono.monotone (Nat.zero_le _)).trans hb, fun i => ?_⟩
  by_cases hi : i+1 < E.order
  · exact ((mono.monotone hi.le).trans hb).trans (Nat.le_mul_of_pos_right _ (pos i))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  have hC : ∑ j, |E.coeffs j| ≤ (B : ℝ) :=
    hc.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  have estimate : (q (i+1) : ℝ) ≤ (B : ℝ) * q i := by
    calc
      (q (i+1) : ℝ) = ∑ j, E.coeffs j * q (k+j.val) := by
        rw [hk, add_comm E.order k]
        exact sol k
      _ ≤ ∑ j, |E.coeffs j| * (q i : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mono.monotone (by omega))) (abs_nonneg _))
      _ ≤ (B : ℝ) * q i := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
  exact_mod_cast estimate

/-- The uniform finite test is exactly the existence of an infinite recurrent
    sequence inside the limiting alphabet. -/
theorem finite_criterion (hp : Nested P) :
    (∃ B d, ∀ n, Accepts P B d n) ↔
    ∃ q : ℕ → ℕ, (∀ i, 0 < q i) ∧ StrictMono q ∧
      (∀ i n, P n (q i)) ∧ Recurrent (fun i => (q i : ℝ)) := by
  constructor
  · rintro ⟨B, d, h⟩
    obtain ⟨q, hq⟩ := path hp h
    exact ⟨q, fun i => ((hq (i+1)).alphabet i (by omega)).1,
      strictMono_nat_of_lt_succ fun i => ((hq (i+2)).step i (by omega)).1,
      fun i n => hp (show n ≤ n+i+1 by omega) _ ((hq (n+i+1)).alphabet i (by omega)).2.2,
      (recurrent_iff_singular _).mpr ⟨d, fun n => (hq n).gram⟩⟩
  · rintro ⟨q, hpos, hmono, hP, hrec⟩
    obtain ⟨B, hb, hB⟩ := bounded_ratios hpos hmono hrec
    obtain ⟨d, hd⟩ := (recurrent_iff_singular _).mp hrec
    have bound : ∀ i, q i ≤ B^(i+1) := by
      intro i
      induction i with
      | zero => simpa using hb
      | succ i ih =>
        rw [pow_succ' B (i+1)]
        exact (hB i).trans (Nat.mul_le_mul_left _ ih)
    exact ⟨B, d, fun n => ⟨q, fun i _ => ⟨hpos i, bound i, hP i n⟩,
      fun i _ => ⟨hmono (Nat.lt_succ_self _), hB i⟩, hd n⟩⟩

end SpecialNumbers
