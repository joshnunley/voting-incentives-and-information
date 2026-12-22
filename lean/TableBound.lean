import TableDesign
import FullGroups

/-! # One pair of tables, many possible winners

For groups of `k j` active names at positions `ρ j` there are elections with identical
tables, one for each active name, on which no lottery can serve every active name. -/

noncomputable section
namespace Voting

theorem design_congr {M : Type*} [Fintype M] {K F : ℕ} [NeZero K] (e : M ≃ Fin K)
    (ρ : M → ℕ) {sh sh' : M → Prop} [DecidablePred sh] [DecidablePred sh'] (h : Fits F ρ sh)
    (h' : Fits F ρ sh') (hs : ∀ c, sh c ↔ sh' c) (s : Fin K) (u : Fin F) :
    design e ρ h s u = design e ρ h' s u := by
  obtain rfl : sh = sh' := funext fun c => propext (hs c)
  congr!

/-- Utility `h` on the first `l` positions. -/
def prefixUtil {m : ℕ} (p : Ballot m) (l : ℕ) (h : ℝ) : Util m :=
  fun a => if (p a : ℕ) < l then h else 0

theorem prefixUtil_consistent {m : ℕ} (p : Ballot m) (l : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Consistent p (prefixUtil p l h) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · unfold prefixUtil; split_ifs; exacts [hh, le_rfl]
  · unfold prefixUtil
    have : (p a : ℕ) ≤ p b := hab
    split_ifs with h₁ h₂
    · exact le_rfl
    · omega
    · exact hh
    · exact le_rfl

theorem prefixUtil_mem {m : ℕ} {D : Domain m} {l : ℕ} {h : ℝ} (hl : l ≤ m) (hD : Flat D l h)
    (p : Ballot m) : prefixUtil p l h ∈ D := by
  classical
  have h₁ := hD ((Finset.univ.filter fun j : Fin m => (j:ℕ) < l).map p.symm.toEmbedding) (by
    rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hl])
  refine (congrArg (· ∈ D) (funext fun a => ?_)).mp h₁
  simp [prefixUtil, Finset.mem_map_equiv]

/-- Number of elements with a property. -/
def count {α : Type*} [Fintype α] (p : α → Prop) : ℕ := by
  classical exact (Finset.univ.filter p).card

theorem count_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by unfold count; congr!

theorem count_false {α : Type*} [Fintype α] : count (fun _ : α => False) = 0 := by
  rw [count_eq, Finset.filter_false, Finset.card_empty]

theorem count_below {n q : ℕ} (h : q ≤ n) : count (fun v : Fin n => (v:ℕ) < q) = q := by
  rw [count_eq, Fin.card_filter_val_lt, min_eq_right h]

section
variable {r : ℕ} (k : Fin r → ℕ) (V : ℕ)

/-- Patterns: one member from each group, or an empty pattern. -/
abbrev Pattern := Choice k ⊕ Fin V

/-- Number of choices that contain a given member of group `j`. -/
def quota (j : Fin r) : ℕ := Fintype.card (Choice k) / k j

/-- The reference placement shows the chosen members. -/
def refShow : Pattern k V → Member k → Prop
  | .inl t, c => t c.1 = c.2
  | .inr _, _ => False

/-- The experiment for `a` hides `a` wherever it was shown and puts it on empty patterns. -/
def expShow (a : Member k) : Pattern k V → Member k → Prop
  | .inl t, c => t c.1 = c.2 ∧ c ≠ a
  | .inr v, c => c = a ∧ (v:ℕ) < quota k a.1

/-- Patterns that differ between the experiment and the reference. -/
def differs (a : Member k) : Pattern k V → Prop
  | .inl t => t a.1 = a.2
  | .inr v => (v:ℕ) < quota k a.1

/-- Patterns on which `a` is shown alone. -/
def alone (a : Member k) : Pattern k V → Prop
  | .inl _ => False
  | .inr v => (v:ℕ) < quota k a.1

variable {k V}

theorem quota_mul (hk : ∀ j, 0 < k j) (j : Fin r) :
    quota k j * k j = Fintype.card (Choice k) := by
  have := card_choice (k := k) j ⟨0, hk j⟩
  exact Nat.div_mul_cancel (Dvd.intro_left _ this)

theorem count_member (hk : ∀ j, 0 < k j) (c : Member k) :
    count (fun t : Choice k => t c.1 = c.2) = quota k c.1 := by
  have h₁ := card_choice (k := k) c.1 c.2
  rw [← quota_mul hk c.1] at h₁
  rw [count_eq]
  exact Nat.eq_of_mul_eq_mul_right (hk c.1) h₁

theorem count_pattern (p : Pattern k V → Prop) :
    count p = count (fun t => p (.inl t)) + count fun v => p (.inr v) := by
  classical
  simp only [count_eq, Finset.card_filter, Fintype.sum_sum_type]

theorem count_ref (hk : ∀ j, 0 < k j) (c : Member k) :
    count (fun t => refShow k V t c) = quota k c.1 := by
  rw [count_pattern]
  exact (congrArg₂ (· + ·) (count_member hk c) count_false).trans (add_zero _)

theorem count_exp (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a c : Member k) :
    count (fun t => expShow k V a t c) = quota k c.1 := by
  rw [count_pattern]
  by_cases h : c = a
  · subst h
    have h₁ : (fun t : Choice k => expShow k V c (.inl t) c) = fun _ => False := by
      funext t; simp [expShow]
    have h₂ : (fun v : Fin V => expShow k V c (.inr v) c) = fun v : Fin V => (v:ℕ) < quota k c.1 := by
      funext v; simp [expShow]
    rw [h₁, h₂, count_false, count_below (hV c.1), zero_add]
  · have h₁ : (fun t : Choice k => expShow k V a (.inl t) c) = fun t => t c.1 = c.2 := by
      funext t; simp [expShow, h]
    have h₂ : (fun v : Fin V => expShow k V a (.inr v) c) = fun _ => False := by
      funext v; simp [expShow, h]
    rw [h₁, h₂, count_false, count_member hk, add_zero]

theorem count_differs (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a : Member k) :
    count (differs k V a) = 2 * quota k a.1 := by
  rw [count_pattern]
  exact (congrArg₂ (· + ·) (count_member hk a) (count_below (hV a.1))).trans (two_mul _).symm

theorem count_alone (hV : ∀ j, quota k j ≤ V) (a : Member k) :
    count (alone k V a) = quota k a.1 := by
  rw [count_pattern]
  exact (congrArg₂ (· + ·) count_false (count_below (hV a.1))).trans (zero_add _)

variable {F : ℕ} {ρ : Fin r → ℕ}

theorem fits_ref (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) (t : Pattern k V) :
    Fits F (fun c : Member k => ρ c.1) (refShow k V t) := by
  refine ⟨fun c _ => hF c.1, ?_⟩
  rcases t with t | v
  · rintro ⟨i, c⟩ ⟨j, d⟩ h₁ h₂ h
    obtain rfl := hρ h
    simp only [refShow] at h₁ h₂
    rw [← h₁, ← h₂]
  · exact fun _ _ h => absurd h id

theorem fits_exp (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) (a : Member k)
    (t : Pattern k V) : Fits F (fun c : Member k => ρ c.1) (expShow k V a t) := by
  refine ⟨fun c _ => hF c.1, ?_⟩
  rcases t with t | v
  · exact fun c d h₁ h₂ h => (fits_ref (V := V) hρ hF (.inl t)).sep c d h₁.1 h₂.1 h
  · exact fun c d h₁ h₂ _ => h₁.1.trans h₂.1.symm

theorem exp_same (a : Member k) (t : Pattern k V) (h : ¬ differs k V a t) (c : Member k) :
    expShow k V a t c ↔ refShow k V t c := by
  rcases t with t | v
  · simp only [expShow, refShow, and_iff_left_iff_imp]
    rintro h₁ rfl
    exact h h₁
  · simp only [expShow, refShow, iff_false]
    exact fun h₁ => h h₁.2

end

section
variable {r : ℕ} {k ρ : Fin r → ℕ} {V F K : ℕ} [NeZero K] [NeZero F] (e : Member k ≃ Fin K)

/-- The voters of the uncorrected family. -/
abbrev Base (k : Fin r → ℕ) (V K F : ℕ) := Pattern k V × Fin K × Fin F

open Classical in
/-- Ballots of the reference family. -/
def refBallots (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) : Base k V K F → Ballot (F + K) :=
  family e (fun c => ρ c.1) fun t => fits_ref hρ hF t

open Classical in
/-- Ballots of the experiment for `a`. -/
def expBallots (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) (a : Member k) :
    Base k V K F → Ballot (F + K) :=
  family e (fun c => ρ c.1) fun t => fits_exp hρ hF a t

open Classical in
/-- Base voters whose ballots differ. -/
def differSet (V K F : ℕ) (a : Member k) : Finset (Base k V K F) :=
  Finset.univ.filter fun v => differs k V a v.1

omit [NeZero K] [NeZero F] in
theorem card_differSet (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a : Member k) :
    (differSet V K F a).card = 2 * quota k a.1 * (K * F) := by
  classical
  have : differSet V K F a = (Finset.univ.filter (differs k V a)) ×ˢ Finset.univ := by
    ext v; simp [differSet]
  rw [this, Finset.card_product, ← count_eq, count_differs hk hV]
  simp

instance : NeZero (F + K) := ⟨by have := NeZero.ne K; omega⟩

/-- Number of neutral pairs of orbits added to the experiment for `a`. -/
def padding (V K F : ℕ) (a : Member k) : ℕ := 2 * V * (K * F) - 2 * quota k a.1 * (K * F)

/-- The corrected experiment for `a`. -/
def experiment (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) (a : Member k) :
    Corrected (F + K) (differSet V K F a) (padding V K F a) → Ballot (F + K) :=
  corrected (refBallots e hρ hF) (expBallots e hρ hF a) (differSet V K F a) (padding V K F a)

omit [NeZero K] [NeZero F] in
theorem padded (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a : Member k) :
    (differSet V K F a).card + padding V K F a = 2 * V * (K * F) := by
  rw [card_differSet hk hV, padding]
  exact Nat.add_sub_cancel' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hV a.1)))

theorem totals_self {m : ℕ} {I : Type*} [Fintype I] (P : I → Ballot m) (a : Fin m) :
    totals P a a = 0 := by simp [totals]

/-- All experiments have the same tables. -/
theorem experiment_tables (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) (hk : ∀ j, 0 < k j)
    (hV : ∀ j, quota k j ≤ V) (a b : Member k) :
    SameTables (experiment (V := V) e hρ hF a) (experiment (V := V) e hρ hF b) := by
  classical
  have key := fun a : Member k => corrected_tables (R := refBallots (V := V) e hρ hF)
    (X := expBallots e hρ hF a) (S := differSet V K F a) (by
      rintro ⟨t, s, u⟩ ht
      simp only [differSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact design_congr e _ _ _ (exp_same a t ht) s u)
    (family_positions e _ _ _ fun c => by
      unfold shows
      rw [← count_eq, ← count_eq, count_exp hk hV, count_ref hk]) (padding V K F a)
  have hp := fun a : Member k => padded (K := K) (F := F) hk hV a
  constructor
  · funext x y
    have h₁ := (key a).1 x y
    have h₂ := (key b).1 x y
    rw [← Nat.cast_add, hp] at h₁ h₂
    exact_mod_cast h₁.trans h₂.symm
  · funext x y
    by_cases hxy : x = y
    · subst hxy; rw [totals_self, totals_self]
    have h₁ := (key a).2 x y hxy
    have h₂ := (key b).2 x y hxy
    rw [← Nat.cast_add, hp] at h₁ h₂
    exact_mod_cast h₁.trans h₂.symm

omit [NeZero K] [NeZero F] in
/-- The number of voters is the same in every experiment. -/
theorem card_experiment (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a : Member k) :
    Fintype.card (Corrected (F + K) (differSet V K F a) (padding V K F a)) =
      Fintype.card (Base k V K F) * (F + K) + 2 * V * (K * F) * 2 * (F + K) := by
  rw [card_corrected, padded hk hV]

end
end Voting
