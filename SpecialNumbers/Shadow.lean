module

public import SpecialNumbers.Distance

/-!
# An equal-order dichotomy

If a word of order at most k stays a bounded distance from the set of
values of Q, it must actually hit that set. We may start arbitrarily
late. The extra column of the Vandermonde matrix is supplied by a
common nonzero error, using a second pigeonhole argument.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Matrix Finset Fast
variable {A k C : ℕ}

theorem constant_error {R x : Fin (k+1) → ℝ} {e : ℝ} (he : e ≠ 0)
    (hr : Function.Injective R) (hx : Function.Injective x) (a : Fin (k+1) → ℝ)
    (eq : ∀ i : Fin (k+1), ∑ j : Fin (k+1),
      a j * (e + ∑ h : Fin k, (R i * x j)^(h.val+1)) = 0) : a = 0 := by
  let z (h : Fin k) := ∑ j : Fin (k+1), a j * x j ^ (h.val+1)
  let b : Fin (k+1) → ℝ := Fin.cons (∑ j, a j * e) z
  have first : b = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero hr
    intro i
    rw [Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
      Fin.val_succ, z, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun (h : Fin k) (j : Fin (k+1)) =>
      a j * x j ^ (h.val+1) * R i ^ (h.val+1)), ← Finset.sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (eq i)
    rw [mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun h _ => by rw [mul_pow]; ring)
  apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
  intro i
  refine Fin.cases ?_ (fun h => ?_) i
  · have c : (∑ j, a j) * e = 0 := by simpa [b, sum_mul] using congrFun first 0
    simpa using (mul_eq_zero.mp c).resolve_right he
  · simpa [b,z] using congrFun first h.succ

private theorem scaled_inj (ha : 1 < A) {α : Type} {f : α → ℕ}
    (hi : Function.Injective f) : Function.Injective (fun i => (A:ℝ)^(f i)) :=
  (pow_right_strictMono₀ (show (1:ℝ) < A by exact_mod_cast ha)).injective.comp hi

/-- The close alternative cannot always have a nonzero error. -/
theorem shadow_hit (ha : 1 < A) (hk : 0 < k)
    {v : ℕ → ℕ} (mv : StrictMono v) {b : ℕ} (hv : ∀ i, v (i+1) ≤ 2^b * v i)
    {d : ℕ} {c : Fin d → ℝ} (law : FullLaw (realOf v) d c) (le : d ≤ k)
    (C N : ℕ) (near : ∀ i ≥ N, ∃ n, Near (v i) (Q A k n) C) :
    ∃ i ≥ N, ∃ n, v i = Q A k n := by
  by_contra! bad
  let L := 2*C+1
  let t (i : ℕ) := N+i*L
  have tn (i : ℕ) : N ≤ t i := Nat.le_add_right _ _
  choose n close using fun i => near (t i) (tn i)
  have inc : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro i
    have gap : t i+2*C < t (i+1) := by
      unfold t
      rw [Nat.succ_mul i L]
      unfold L
      omega
    exact sampled_strict ha mv (by omega) (close i) (close (i+1)) gap
  let D := (2*C+1)*k+1
  let H := b*(D*L)+(k+2*C)
  have bound (i : ℕ) (j : Fin D) : n (i+j.val) - n i ≤ H := by
    apply index_close (l := b*(D*L)) ha hk (close i) (close (i+j.val))
    have le' : t (i+j.val) ≤ t i+D*L := by
      unfold t
      rw [add_mul, ← add_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt.le) _
    exact (mv.monotone le').trans (step_upper hv (t i) (D*L))
  let err (i : ℕ) : Fin (2*C+1) := ⟨v (t i) + C - Q A k (n i), by
    have := (close i).2
    omega⟩
  let pat (i : ℕ) (j : Fin D) : Fin (H+1) × Fin (2*C+1) :=
    (⟨n (i+j.val)-n i, Nat.lt_succ_of_le (bound i j)⟩,err (i+j.val))
  obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber pat
  let ρ : Fin (k+1) ↪ ↥(pat ⁻¹' {p}) :=
    (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let r (i) := (ρ i).val
  have pr (i) : pat (r i) = p := (ρ i).property
  have rinj : Function.Injective r := Subtype.val_injective.comp ρ.injective
  obtain ⟨σ,same⟩ := repetition (k := k) (fun j => (p j).2) (by
    simp only [Fintype.card_fin]
    exact Nat.lt_succ_self _)
  let x (j) := (p (σ j)).1.val
  let E : ℝ := ((p (σ 0)).2.val:ℝ)-C
  have st (i j) : n (r i + (σ j).val) = n (r i) + x j := by
    have eq := congrArg (fun z => z.1.val) (congrFun (pr i) (σ j))
    exact (Nat.add_sub_of_le (inc.monotone (Nat.le_add_right _ _))).symm.trans
      (congrArg (n (r i) + ·) eq)
  have xin : Function.Injective x := by
    intro i j e
    apply σ.injective
    apply Fin.ext
    suffices r 0 + (σ i).val = r 0 + (σ j).val from Nat.add_left_cancel this
    apply inc.injective
    rw [st, st, e]
  have term (i j) : (v (t (r i+(σ j).val)):ℝ) = E + Q A k (n (r i+(σ j).val)) := by
    have er : (err (r i+(σ j).val)).val = (p (σ 0)).2.val :=
      congrArg Fin.val ((congrArg Prod.snd (congrFun (pr i) (σ j))).trans (same j))
    have e := error_signed (close (r i+(σ j).val))
    unfold err at er
    dsimp only at er
    rw [er] at e
    exact e
  have ne : E ≠ 0 := by
    intro e
    have h := term 0 0
    rw [e, zero_add] at h
    exact bad _ (tn _) _ (Nat.cast_injective (R := ℝ) h)
  obtain ⟨a,nonzero,rel⟩ := shifts_relation law (Nat.lt_succ_of_le le)
    (fun j => (σ j).val*L)
  apply nonzero
  refine constant_error ne (scaled_inj ha (inc.injective.comp rinj))
    (scaled_inj ha xin) a (fun i => ?_)
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (rel (t (r i)))
  congr 1
  have z : t (r i) + (σ j).val*L = t (r i + (σ j).val) := by
    simp [t,add_mul,add_assoc]
  rw [realOf, z, term, st]
  unfold Q
  push_cast
  simp [pow_add]

theorem hit_or_far (ha : 1 < A) (hk : 0 < k)
    {v : ℕ → ℕ} (hv : v ∈ boundedWords k) (C N : ℕ) :
    ∃ i ≥ N, (∃ n, v i = Q A k n) ∨ (∀ n, ¬ Near (v i) (Q A k n) C) := by
  by_cases close : ∀ i ≥ N, ∃ n, Near (v i) (Q A k n) C
  · obtain ⟨pos,mv,d,_,le,c,law⟩ := hv
    obtain ⟨b,_,bound⟩ := bounded_ratios pos mv ⟨⟨d,c⟩,law⟩
    have growth (i) : v (i+1) ≤ 2^b * v i :=
      (bound i).trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    obtain ⟨i,hi,h⟩ := shadow_hit ha hk mv growth law le C N close
    exact ⟨i,hi,Or.inl h⟩
  · push Not at close
    obtain ⟨i,hi,h⟩ := close
    exact ⟨i,hi,Or.inr h⟩

end SpecialNumbers.Layers
end
