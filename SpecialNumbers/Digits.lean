module

public import SpecialNumbers.Compact

/-!
# Closed windows seen through finite binary prefixes

The only information about r used in a level-n test is its sign and the
integer part of 2^n times its magnitude (including n=0 for the integer part).
Endpoints are retained.  Their interpretation is handled separately.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Filter Finset

def lower (s : ℝ) (n : ℕ) : ℝ := (⌊s * 2^n⌋ : ℝ) / 2^n

def upper (s : ℝ) (n : ℕ) : ℝ := ((⌊s * 2^n⌋ : ℝ) + 1) / 2^n

/-- The reflected floor cells for negative slopes are shifted by one. -/
def shift (r : ℝ) : ℝ := if r < 0 then 1 else 0

def Window (r : ℝ) (q : ℕ) : Prop :=
  ∃ m ∈ Icc 1 q, (q : ℝ) ≤ m * |r| + shift r ∧
                      (m : ℝ) * |r| + shift r ≤ (q : ℝ) + 1

def Hits (r : ℝ) (q m k : ℕ) : Prop :=
  lower |r| k ≤ 1 ∨
  ((q : ℝ) ≤ (m : ℝ) * upper |r| k + shift r ∧
    (m : ℝ) * lower |r| k + shift r ≤ (q : ℝ) + 1)

/-- A finite, rational-arithmetic mask on positive integers. -/
def DigitMask (r : ℝ) (n q : ℕ) : Prop :=
  ∃ m ∈ Icc 1 q, ∀ k, k ≤ n → Hits r q m k

theorem mask_nested (r : ℝ) : Nested (DigitMask r) := by
  rintro i j hij q ⟨m, hm, h⟩
  exact ⟨m, hm, fun k hk => h k (hk.trans hij)⟩

theorem enclose (s : ℝ) (n : ℕ) : lower s n ≤ s ∧ s < upper s n := by
  have h : (0 : ℝ) < 2^n := by positivity
  exact ⟨(div_le_iff₀ h).mpr (Int.floor_le _), (lt_div_iff₀ h).mpr (Int.lt_floor_add_one _)⟩

private theorem precise (s : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∃ n, s - δ < lower s n ∧ upper s n < s + δ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1 : ℝ) < 2 by norm_num)
  have h2 : (0 : ℝ) < 2^n := by positivity
  have small := (one_div_lt h2 h).mpr hn
  have gap : upper s n = lower s n + 1 / 2^n := by
    unfold upper lower
    exact add_div _ _ _
  have ⟨l, u⟩ := enclose s n
  exact ⟨n, by linarith, by linarith⟩

private theorem hits_limit {r : ℝ} {q m : ℕ} (hs : 1 < |r|) (hm : 0 < m)
    (h : ∀ k, Hits r q m k) :
    (q : ℝ) ≤ m * |r| + shift r ∧ (m : ℝ) * |r| + shift r ≤ (q : ℝ) + 1 := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have aux : ∀ ε : ℝ, 0 < ε →
      (q : ℝ) < m * |r| + shift r + ε ∧
      (m : ℝ) * |r| + shift r < (q : ℝ) + 1 + ε := by
    intro ε he
    let δ := min (|r| - 1) (ε / m)
    have hd : 0 < δ := lt_min (by linarith) (div_pos he pos)
    have d1 : δ ≤ |r| - 1 := min_le_left _ _
    have d2 : δ * m ≤ ε := (le_div_iff₀ pos).mp (min_le_right _ _)
    obtain ⟨k, l, u⟩ := precise |r| hd
    obtain ⟨hq, hv⟩ := (h k).resolve_left (by linarith)
    constructor
    · nlinarith only [hq, d2, mul_lt_mul_of_pos_left u pos]
    · nlinarith only [hv, d2, mul_lt_mul_of_pos_left l pos]
  constructor
  · by_contra! hh
    have e := (aux _ (sub_pos.mpr hh)).1
    linarith
  · by_contra! hh
    have e := (aux _ (sub_pos.mpr hh)).2
    linarith

/-- A surviving positive symbol is in an actual closed window, unless the
    magnitude is at most one. Its witnessing multiplier cannot drift with n. -/
theorem mask_limit {r : ℝ} {q : ℕ} (hq : 0 < q) :
    (∀ n, DigitMask r n q) ↔ |r| ≤ 1 ∨ Window r q := by
  constructor
  · intro hp
    by_cases hs : |r| ≤ 1
    · exact Or.inl hs
    have freq : ∃ᶠ n in (atTop : Filter ℕ), DigitMask r n q :=
      (Eventually.of_forall hp).frequently
    unfold DigitMask at freq
    obtain ⟨m, hm, many⟩ := (frequently_exists_finset _).mp freq
    refine Or.inr ⟨m, hm, hits_limit (lt_of_not_ge hs) (mem_Icc.mp hm).1 ?_⟩
    intro k
    obtain ⟨n, le, e⟩ := frequently_atTop.mp many k
    exact e k le
  · rintro (hs | ⟨m, hm, low, high⟩) n
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hq⟩, fun k _ => Or.inl ((enclose |r| k).1.trans hs)⟩
    · refine ⟨m, hm, fun k _ => Or.inr ⟨low.trans ?_, le_trans ?_ high⟩⟩
      · exact add_le_add (mul_le_mul_of_nonneg_left (enclose |r| k).2.le
          (Nat.cast_nonneg m)) le_rfl
      · exact add_le_add (mul_le_mul_of_nonneg_left (enclose |r| k).1
          (Nat.cast_nonneg m)) le_rfl

/-- The classification, stated as boundedness of two finite-test parameters. -/
def Survives (r : ℝ) : Prop := ∃ B d, ∀ n, Accepts (DigitMask r) B d n

theorem survives_iff (r : ℝ) :
    Survives r ↔ ∃ q : ℕ → ℕ, (∀ i, 0 < q i) ∧ StrictMono q ∧
      (∀ i, |r| ≤ 1 ∨ Window r (q i)) ∧ Recurrent (fun i => (q i : ℝ)) := by
  rw [Survives, finite_criterion (mask_nested r)]
  constructor
  · rintro ⟨q, pos, mono, mem, rec⟩
    exact ⟨q, pos, mono, fun i => (mask_limit (pos i)).mp (mem i), rec⟩
  · rintro ⟨q, pos, mono, mem, rec⟩
    exact ⟨q, pos, mono, fun i => (mask_limit (pos i)).mpr (mem i), rec⟩

end SpecialNumbers
