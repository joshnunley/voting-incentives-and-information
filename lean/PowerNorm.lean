import SymNorm

/-! # Power norms as symmetric norms -/

noncomputable section
open scoped ENNReal
namespace Voting

/-- The power norm of order `p`, with the maximum for `p = ∞`. -/
def powNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) : SymNorm m where
  N u := ‖WithLp.toLp p u‖
  add_le u v := by rw [WithLp.toLp_add]; exact norm_add_le _ _
  smul c u := by rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  perm σ u := by
    have h := (LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ σ.symm).norm_map (WithLp.toLp p u)
    rw [← h]
    congr 1
  sign s u hs := by
    have hs' : ∀ i, ‖(s * u) i‖ = ‖u i‖ := fun i => by
      rcases hs i with h | h <;> simp [h]
    rcases p.trichotomy with h | h | h
    · have := Fact.out (p := 1 ≤ p); rw [h] at this; simp at this
    · subst h; simp only [PiLp.norm_eq_ciSup, hs']
    · simp only [PiLp.norm_eq_sum h, hs']
  single i := by exact (PiLp.norm_single p (fun _ => ℝ) i 1).trans norm_one

theorem powNorm_top (m : ℕ) (u : Fin m → ℝ) : (powNorm ∞ m).N u = ⨆ i, |u i| := by
  simp only [powNorm, PiLp.norm_eq_ciSup, Real.norm_eq_abs]

theorem powNorm_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℕ) (u : Fin m → ℝ) :
    (powNorm p m).N u = (∑ i, |u i| ^ p.toReal) ^ (1 / p.toReal) := by
  have h : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  simp only [powNorm, PiLp.norm_eq_sum h, Real.norm_eq_abs]

/-- The exponent of the prefix norms. -/
def powExp (p : ℝ≥0∞) : ℝ := (p.toReal)⁻¹

theorem powNorm_prefix (p : ℝ≥0∞) [Fact (1 ≤ p)] {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (powNorm p m).prefixNorm j = (j:ℝ) ^ powExp p := by
  have h₀ : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hp : p = ∞
  · subst hp
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    rw [SymNorm.prefixNorm, powNorm_top, powExp]
    simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero]
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · unfold SymNorm.ones; split_ifs <;> simp
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ ?_
      rw [SymNorm.ones, if_pos (by simp; omega)]
      simp
  · have h : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
    rw [SymNorm.prefixNorm, powNorm_real hp, powExp, one_div]
    congr 1
    have : ∀ i : Fin m, |SymNorm.ones (Finset.univ.filter fun i : Fin m => (i:ℕ) < j) i| ^ p.toReal =
        if (i:ℕ) < j then 1 else 0 := by
      intro i
      simp only [SymNorm.ones, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs
      · simp
      · simp [h.ne']
    simp only [this]
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hjm]

theorem powExp_bounds (p : ℝ≥0∞) [Fact (1 ≤ p)] : 0 ≤ powExp p ∧ powExp p ≤ 1 := by
  refine ⟨inv_nonneg.mpr ENNReal.toReal_nonneg, ?_⟩
  by_cases hp : p = ∞
  · subst hp; simp [powExp]
  · refine inv_le_one_of_one_le₀ ?_
    have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr (Fact.out (p := 1 ≤ p))
    simpa using this

theorem powExp_injective {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : powExp p = powExp q) :
    p = q := by
  have hp₀ : p ≠ 0 := (one_pos.trans_le (Fact.out (p := 1 ≤ p))).ne'
  have hq₀ : q ≠ 0 := (one_pos.trans_le (Fact.out (p := 1 ≤ q))).ne'
  have h' := inv_injective h
  rcases ENNReal.toReal_eq_toReal_iff p q |>.mp h' with h | ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · exact absurd h hp₀
  · exact absurd h hq₀

/-- Nonnegative vectors of `1`-norm one are the unit-sum utilities. -/
theorem powNorm_one_domain {m : ℕ} {u : Util m} (hu : ∀ a, 0 ≤ u a) :
    u ∈ (powNorm 1 m).domain false ↔ u ∈ unitSum m := by
  have h : (powNorm 1 m).N u = ∑ a, u a := by
    rw [powNorm_real ENNReal.one_ne_top]
    simp [abs_of_nonneg (hu _)]
  constructor
  · rintro ⟨h₁, _⟩; rw [h] at h₁; exact h₁
  · intro h₁; exact ⟨h.trans h₁, by simp⟩

/-- Nonnegative vectors of maximum one with a zero are the unit-range utilities. -/
theorem powNorm_top_domain {m : ℕ} [NeZero m] {u : Util m} (hu : ∀ a, 0 ≤ u a) :
    u ∈ (powNorm ∞ m).domain true ↔ u ∈ unitRange m := by
  have h : (powNorm ∞ m).N u = ⨆ a, u a := by
    rw [powNorm_top]; simp only [abs_of_nonneg (hu _)]
  have hb : BddAbove (Set.range u) := (Set.finite_range u).bddAbove
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h] at h₁
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := u)
    exact ⟨fun a => h₁ ▸ le_ciSup hb a, ⟨a, ha.trans h₁⟩, h₂ rfl⟩
  · rintro ⟨h₁, ⟨a, ha⟩, h₂⟩
    exact ⟨h.trans (le_antisymm (ciSup_le h₁) (ha ▸ le_ciSup hb a)), fun _ => h₂⟩

end Voting
