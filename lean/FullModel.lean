import Mathlib

/-! # Rankings, utilities and distortion

The model of Section 2. A ballot sends each candidate to its position, counted
from zero. Utilities are nonnegative and weakly decreasing along the ballot.
The distortion of a rule is the supremum, over all electorate sizes, profiles and
consistent utilities in a domain, of the welfare of a candidate divided by the
expected welfare of the lottery. Division takes place in the extended nonnegative
reals, so a lottery of zero welfare has infinite distortion. -/

noncomputable section
open scoped ENNReal
namespace Voting

abbrev Ballot (m : ℕ) := Equiv.Perm (Fin m)
abbrev Profile (n m : ℕ) := Fin n → Ballot m
abbrev Util (m : ℕ) := Fin m → ℝ
abbrev Domain (m : ℕ) := Set (Util m)

variable {m n : ℕ}

/-- Nonnegative and weakly decreasing along the ballot. Ties are allowed. -/
def Consistent (p : Ballot m) (u : Util m) : Prop :=
  (∀ a, 0 ≤ u a) ∧ ∀ a b, p a ≤ p b → u b ≤ u a

/-- Utilities summing to one. -/
def unitSum (m : ℕ) : Domain m := {u | ∑ a, u a = 1}
/-- Maximum one and minimum zero (nonnegativity is part of `Consistent`). -/
def unitRange (m : ℕ) : Domain m := {u | (∀ a, u a ≤ 1) ∧ (∃ a, u a = 1) ∧ ∃ a, u a = 0}
/-- A nonempty proper set of approved candidates. -/
def binary (m : ℕ) : Domain m := {u | (∀ a, u a = 0 ∨ u a = 1) ∧ (∃ a, u a = 1) ∧ ∃ a, u a = 0}
/-- Entries at most one and total at least one. -/
def balanced (m : ℕ) : Domain m := {u | (∀ a, u a ≤ 1) ∧ 1 ≤ ∑ a, u a}

/-- A rule returns a list of numbers for every electorate size and profile. -/
abbrev Rule (m : ℕ) := ∀ n : ℕ, Profile n m → Fin m → ℝ

def Lottery (q : Fin m → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1
def Rule.Valid (f : Rule m) : Prop := ∀ n (P : Profile n m), Lottery (f n P)

/-- Mean utility of a candidate. -/
def welfare (u : Fin n → Util m) (a : Fin m) : ℝ := (∑ i, u i a) / n
/-- Expected welfare of a lottery. -/
def expected (q : Fin m → ℝ) (u : Fin n → Util m) : ℝ := ∑ a, q a * welfare u a

def Admissible (D : Domain m) (P : Profile n m) (u : Fin n → Util m) : Prop :=
  ∀ i, u i ∈ D ∧ Consistent (P i) (u i)

/-- Worst ratio of the welfare of a candidate to the welfare of the rule. -/
def distortion (f : Rule m) (D : Domain m) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (P : Profile n m) (u : Fin n → Util m) (_ : Admissible D P u)
    (a : Fin m), ENNReal.ofReal (welfare u a) / ENNReal.ofReal (expected (f n P) u)

/-- Optimal distortion over all randomized rules. -/
def optimal (D : Domain m) : ℝ≥0∞ := ⨅ (f : Rule m) (_ : f.Valid), distortion f D

theorem welfare_nonneg {D : Domain m} {P : Profile n m} {u : Fin n → Util m}
    (h : Admissible D P u) (a : Fin m) : 0 ≤ welfare u a :=
  div_nonneg (Finset.sum_nonneg fun i _ => (h i).2.1 a) (Nat.cast_nonneg n)

theorem expected_nonneg {D : Domain m} {P : Profile n m} {u : Fin n → Util m}
    (h : Admissible D P u) {q : Fin m → ℝ} (hq : ∀ a, 0 ≤ q a) : 0 ≤ expected q u :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (welfare_nonneg h a)

/-- The guarantee expressed without division. -/
def Meets (f : Rule m) (D : Domain m) (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (P : Profile n m) (u : Fin n → Util m), Admissible D P u →
    ∀ a, welfare u a ≤ c * expected (f n P) u

theorem distortion_le_iff {f : Rule m} (hf : f.Valid) {D : Domain m} {c : ℝ} (hc : 0 < c) :
    distortion f D ≤ ENNReal.ofReal c ↔ Meets f D c := by
  have key : ∀ (n : ℕ) (P : Profile n m) (u : Fin n → Util m), Admissible D P u → ∀ a,
      (ENNReal.ofReal (welfare u a) / ENNReal.ofReal (expected (f n P) u) ≤ ENNReal.ofReal c ↔
        welfare u a ≤ c * expected (f n P) u) := by
    intro n P u hu a
    have he := expected_nonneg hu (hf n P).1
    rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le he)]
  unfold distortion Meets
  simp only [iSup_le_iff]
  exact ⟨fun h n hn P u hu a => (key n P u hu a).mp (h n hn P u hu a),
    fun h n hn P u hu a => (key n P u hu a).mpr (h n hn P u hu a)⟩

/-- A bound on every finite guarantee is a bound on the distortion. -/
theorem le_distortion {f : Rule m} (hf : f.Valid) {D : Domain m} {c₀ : ℝ}
    (h : ∀ c, 0 < c → Meets f D c → c₀ ≤ c) : ENNReal.ofReal c₀ ≤ distortion f D := by
  by_contra hn
  obtain ⟨r, hr, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp (not_le.mp hn)
  have hp : 0 < r := by
    rcases hr.eq_or_lt with rfl | hp
    · simp at h₁
    · exact hp
  exact absurd (ENNReal.ofReal_le_ofReal (h r hp ((distortion_le_iff hf hp).mp h₁.le))) (not_le.mpr h₂)

theorem le_optimal {D : Domain m} {c₀ : ℝ}
    (h : ∀ f : Rule m, f.Valid → ∀ c, 0 < c → Meets f D c → c₀ ≤ c) :
    ENNReal.ofReal c₀ ≤ optimal D :=
  le_iInf₂ fun f hf => le_distortion hf (h f hf)

theorem optimal_le {f : Rule m} (hf : f.Valid) {D : Domain m} {c : ℝ} (hc : 0 < c)
    (h : Meets f D c) : optimal D ≤ ENNReal.ofReal c :=
  (iInf₂_le f hf).trans ((distortion_le_iff hf hc).mpr h)

theorem distortion_mono {f : Rule m} {D E : Domain m} (h : D ⊆ E) :
    distortion f D ≤ distortion f E := by
  unfold distortion
  refine iSup_mono fun n => iSup_mono fun hn => iSup_mono fun P => iSup_mono fun u => ?_
  exact iSup_mono' fun hu => ⟨fun i => ⟨h (hu i).1, (hu i).2⟩, le_rfl⟩

theorem optimal_mono {D E : Domain m} (h : D ⊆ E) : optimal D ≤ optimal E :=
  iInf₂_mono fun _ _ => distortion_mono h

theorem binary_subset_unitRange : binary m ⊆ unitRange m := by
  rintro u ⟨h, h₁, h₀⟩
  exact ⟨fun a => (h a).elim (fun h => h.le.trans zero_le_one) (fun h => h.le), h₁, h₀⟩

/-- Nonnegative utilities of unit range are balanced. -/
theorem unitRange_balanced {u : Util m} (h : u ∈ unitRange m) (h₀ : ∀ a, 0 ≤ u a) :
    u ∈ balanced m := by
  obtain ⟨h₁, ⟨a, ha⟩, _⟩ := h
  exact ⟨h₁, ha ▸ Finset.single_le_sum (fun b _ => h₀ b) (Finset.mem_univ a)⟩

theorem unitSum_balanced {u : Util m} (h : u ∈ unitSum m) (h₀ : ∀ a, 0 ≤ u a) :
    u ∈ balanced m := by
  have hs : ∑ a, u a = 1 := h
  exact ⟨fun a => hs ▸ Finset.single_le_sum (fun b _ => h₀ b) (Finset.mem_univ a), hs.ge⟩

/-- Pick a lottery on every profile. The same rule serves all listed domains. -/
theorem exists_rule [NeZero m] {L : Type*} {D : L → Domain m} {c : L → ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ P : Profile n m, ∃ q, Lottery q ∧ ∀ l (u : Fin n → Util m),
      Admissible (D l) P u → ∀ a, welfare u a ≤ c l * expected q u) :
    ∃ f : Rule m, f.Valid ∧ ∀ l, Meets f (D l) (c l) := by
  classical
  let e : Fin m → ℝ := Pi.single 0 1
  have he : Lottery e := by
    refine ⟨fun a => ?_, by simp [e]⟩
    by_cases ha : a = 0
    · subst ha; simp [e]
    · simp [e, ha]
  refine ⟨fun n P => if hn : 0 < n then (h n hn P).choose else e, ?_, ?_⟩
  · intro n P
    by_cases hn : 0 < n
    · simpa only [dif_pos hn] using (h n hn P).choose_spec.1
    · simpa only [dif_neg hn] using he
  · intro l n hn P u hu a
    simpa only [dif_pos hn] using (h n hn P).choose_spec.2 l u hu a

end Voting
