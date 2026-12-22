import PowerNorm
import PowerMin

/-! # Classes of rules between fixed scores and restricted rules

Balanced utilities are covered by credit from the two familiar normalizations, and a sequence of
rules can be chosen once for all levels of accuracy. -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- Least distortion in a class of rules. -/
def optimalIn {m : ℕ} (C : Rule m → Prop) (D : Domain m) : ℝ≥0∞ :=
  ⨅ (f : Rule m) (_ : f.Valid ∧ C f), distortion f D

/-- A class that contains the fixed rank scores and only restricted rules. The strategyproof
rules, the rules that see the position matrix, and the rules that see the position matrix and
all head-to-head totals are examples. -/
def Between (C : ∀ m, Rule m → Prop) : Prop :=
  ∀ m, ∀ f : Rule m, (ScoreRule f → C m f) ∧ (C m f → Restricted f)

theorem between_position : Between fun _ f => PositionRule f :=
  fun _ _ => ⟨fun h => h.position, fun h => Or.inl h.table⟩

theorem between_table : Between fun _ f => TableRule f :=
  fun _ _ => ⟨fun h => h.position.table, Or.inl⟩

theorem Truthful.mono {m : ℕ} {f : Rule m} {D E : Domain m} (h : Truthful f E) (hDE : D ⊆ E) :
    Truthful f D := fun n P i p u hu hc => h n P i p u (hDE hu) hc

theorem between_truthful (D : ∀ m, Domain m) (h : ∀ m, Rich (D m)) :
    Between fun m f => Truthful f (D m) := fun m _ =>
  ⟨fun h => h.truthful.mono (Set.subset_univ _), fun hf => Or.inr ⟨D m, h m, hf⟩⟩

theorem binary_rich {m : ℕ} : Rich (binary m) := fun j hj hjm => by
  classical
  refine ⟨1, one_pos, fun S hS => ⟨fun a => ?_, ?_, ?_⟩⟩
  · by_cases h : a ∈ S <;> simp [h]
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨a, by simp [ha]⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
      by_contra hcon
      have : S = Finset.univ := by ext a; simpa using not_exists_not.mp hcon a
      rw [this, Finset.card_univ, Fintype.card_fin] at hS
      omega
    exact ⟨a, by simp [ha]⟩

theorem unitSum_rich {m : ℕ} : Rich (unitSum m) := fun j hj _ => by
  classical
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  refine ⟨1 / j, by positivity, fun S hS => ?_⟩
  change ∑ a, (if a ∈ S then 1 / (j:ℝ) else 0) = 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS, nsmul_eq_mul,
    mul_one_div_cancel hjr.ne']

/-- Credit under both familiar normalizations covers every balanced utility. -/
theorem balanced_meets {m : ℕ} {f : Rule m} {c₁ c₀ : ℝ} (h₁ : Pays f (fun j => (j:ℝ)) c₁)
    (h₀ : Pays f (fun _ => 1) c₀) {D : Domain m}
    (hD : ∀ u ∈ D, (∀ a, 0 ≤ u a) → u ∈ balanced m) : Meets f D (c₁ + c₀) := by
  intro n hn P u hadm x
  have hadm' : Admissible Set.univ P u := fun i => ⟨trivial, (hadm i).2⟩
  have hu₀ : ∀ i, 0 ≤ u i x := fun i => (hadm i).2.1 x
  have hr : ∀ i, (0:ℝ) < ((P i x : ℕ) + 1 : ℕ) := fun i => Nat.cast_pos.mpr (Nat.succ_pos _)
  have hbal := fun i => hD _ (hadm i).1 (hadm i).2.1
  -- a name in position `r` leaves total at least `r` times its value
  have htot : ∀ i, ((P i x : ℕ) + 1 : ℕ) * u i x ≤ ∑ y, u i y := by
    intro i
    have h₂ : ((Finset.univ.filter fun y => P i y ≤ P i x).card : ℝ) = ((P i x : ℕ) + 1 : ℕ) := by
      have : (Finset.univ.filter fun y => P i y ≤ P i x) =
          (Finset.univ.filter fun j : Fin m => (j:ℕ) < P i x + 1).map (P i).symm.toEmbedding := by
        ext y
        simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_symm, Fin.le_def]
        omega
      rw [this, Finset.card_map, Fin.card_filter_val_lt, min_eq_right (P i x).isLt]
    rw [← h₂, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun y hy => (hadm i).2.2 y x (Finset.mem_filter.mp hy).2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => (hadm i).2.1 y
  have h₃ := h₁ n hn P u hadm' x (fun i => min (u i x) (1 / ((P i x : ℕ) + 1 : ℕ))) fun i => by
    refine ⟨le_min (hu₀ i) (one_div_pos.mpr (hr i)).le, min_le_left _ _, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right
        (min_le_right (u i x) (1 / (((P i x : ℕ) + 1 : ℕ) : ℝ))) (hr i).le
      rwa [one_div_mul_cancel (hr i).ne'] at this
    · rw [sub_self, zero_mul, add_zero]; exact (hbal i).2
  have h₄ := h₀ n hn P u hadm' x
    (fun i => u i x - min (u i x) (1 / ((P i x : ℕ) + 1 : ℕ))) fun i => by
    have h₅ : 0 ≤ min (u i x) (1 / (((P i x : ℕ) + 1 : ℕ) : ℝ)) :=
      le_min (hu₀ i) (one_div_pos.mpr (hr i)).le
    refine ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ h₅, ?_, ?_⟩
    · have := (hbal i).1 x
      linarith
    · rcases le_total (u i x) (1 / (((P i x : ℕ) + 1 : ℕ) : ℝ)) with h | h
      · rw [min_eq_left h, sub_self, mul_zero, add_zero]; exact (hbal i).2
      · rw [min_eq_right h]
        refine le_trans (le_of_eq ?_) (sub_le_self _ (sub_nonneg.mpr h) |>.trans (htot i))
        have := (hr i).ne'
        field_simp
        ring
  have h₅ : welfare u x = (∑ i, min (u i x) (1 / (((P i x : ℕ) + 1 : ℕ) : ℝ))) / n +
      (∑ i, (u i x - min (u i x) (1 / (((P i x : ℕ) + 1 : ℕ) : ℝ)))) / n := by
    rw [← add_div, ← Finset.sum_add_distrib, welfare]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h₅, add_mul]
  exact add_le_add h₃ h₄

/-- The uniform lottery is a score rule. -/
theorem exists_scoreRule (m : ℕ) (hm : 0 < m) : ∃ f : Rule m, f.Valid ∧ ScoreRule f := by
  have : NeZero m := ⟨hm.ne'⟩
  have h : ScoreRule (scoreRule (fun _ : Fin m => 0) 1) :=
    ⟨_, _, fun _ => le_rfl, fun _ _ _ => le_rfl, zero_le_one, by simp, rfl⟩
  exact ⟨_, h.valid, h⟩

/-- One sequence of rules serves every level of accuracy. -/
theorem diagonal {A : ∀ m, Rule m → Prop} {Q : ℝ → ∀ m, Rule m → Prop}
    (h₀ : ∀ m, 0 < m → ∃ f, A m f) (hmono : ∀ θ θ' m f, 0 < θ → θ ≤ θ' → Q θ' m f → Q θ m f)
    (h : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop, ∃ f, A m f ∧ Q θ m f) :
    ∃ f : ∀ m, Rule m, (∀ m, 0 < m → A m (f m)) ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop, Q θ m (f m) := by
  classical
  let lev : ℕ → ℝ := fun k => k / (k + 1)
  let S : ℕ → ℕ → Prop := fun m k => k = 0 ∨ ∃ f, A m f ∧ Q (lev k) m f
  have hS : ∀ m, S m (Nat.findGreatest (S m) m) := fun m =>
    Nat.findGreatest_spec (P := S m) (Nat.zero_le m) (Or.inl rfl)
  have hch : ∀ m, ∃ f : Rule m, 0 < m → A m f ∧
      (Nat.findGreatest (S m) m = 0 ∨ Q (lev (Nat.findGreatest (S m) m)) m f) := by
    intro m
    by_cases hm : 0 < m
    · rcases hS m with hk | ⟨f, hf⟩
      · obtain ⟨f, hf⟩ := h₀ m hm
        exact ⟨f, fun _ => ⟨hf, Or.inl hk⟩⟩
      · exact ⟨f, fun _ => ⟨hf.1, Or.inr hf.2⟩⟩
    · exact ⟨fun _ _ _ => 0, fun h => absurd h hm⟩
  choose f hf using hch
  refine ⟨f, fun m hm => (hf m hm).1, fun θ hθ hθ₁ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (θ / (1 - θ))
  have hk₀ : (0:ℝ) < k := lt_of_lt_of_le (div_pos hθ (by linarith)) hk
  have hklev : ∀ i : ℕ, k ≤ i → θ ≤ lev i := by
    intro i hi
    have hi' : (k:ℝ) ≤ i := by exact_mod_cast hi
    change θ ≤ (i:ℝ) / (i + 1)
    rw [div_le_iff₀ (by linarith)] at hk
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlev₁ : lev k < 1 := by
    change (k:ℝ) / (k + 1) < 1
    rw [div_lt_one (by positivity)]; linarith
  have hlev₀ : 0 < lev k := by change (0:ℝ) < k / (k + 1); positivity
  filter_upwards [h (lev k) hlev₀ hlev₁, eventually_ge_atTop k, eventually_gt_atTop 0]
    with m hex hkm hm
  have hle : k ≤ Nat.findGreatest (S m) m := Nat.le_findGreatest hkm (Or.inr hex)
  rcases (hf m hm).2 with h₁ | h₁
  · have : k = 0 := by omega
    rw [this] at hk₀
    simp at hk₀
  · exact hmono _ _ m _ hθ (hklev _ hle) h₁

end Voting
