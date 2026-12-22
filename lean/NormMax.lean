import NormMix

/-! # Maximizing lists and small changes of the program -/

noncomputable section
namespace Voting

/-- Keep the steps that end by one. -/
def trim (x : ℕ → ℝ) (j : ℕ) : ℝ := if cum x j ≤ 1 then x j else 0

theorem trim_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ℕ) : 0 ≤ trim x j := by
  unfold trim; split_ifs; exacts [hx j, le_rfl]

theorem trim_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ℕ) : trim x j ≤ x j := by
  unfold trim; split_ifs; exacts [le_rfl, hx j]

theorem cum_trim_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ℕ) : cum (trim x) j ≤ cum x j :=
  Finset.sum_le_sum fun i _ => trim_le hx i

theorem cum_trim_le_one {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ℕ) : cum (trim x) j ≤ 1 := by
  by_cases h : cum x j ≤ 1
  · exact (cum_trim_le hx j).trans h
  induction j with
  | zero => rw [cum_zero, trim, if_neg h]; exact zero_le_one
  | succ j ih =>
    rw [cum_succ, trim, if_neg h, add_zero]
    by_cases h' : cum x j ≤ 1
    · exact (cum_trim_le hx j).trans h'
    · exact ih h'

namespace Reward
variable {φ ψ : ℕ → ℝ → ℝ} (h : Reward φ 1)
include h

theorem score_trim (m : ℕ) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) : score φ m x ≤ score φ m (trim x) := by
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : cum x j ≤ 1
  · have : trim x j = x j := if_pos hj
    rw [this]
    exact mul_le_mul_of_nonneg_left (h.anti j (cum_trim_le hx j)) (hx j)
  · rw [h.zero j _ (not_le.mp hj).le, mul_zero]
    exact mul_nonneg (trim_nonneg hx j) (h.nonneg _ _)

/-- Rewards that differ by at most `ε` have values that differ by at most `ε`. -/
theorem value_close (h' : Reward ψ 1) {ε : ℝ} (hε : 0 ≤ ε) (hle : ∀ j X, 0 ≤ X → φ j X ≤ ψ j X + ε)
    (m : ℕ) : listValue φ m ≤ listValue ψ m + ε := by
  refine value_le fun x hx => (h.score_trim m hx).trans ?_
  have h₁ : score φ m (trim x) ≤ score ψ m (trim x) + (∑ j ∈ Finset.range m, trim x j) * ε := by
    unfold score
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hle j (cum (trim x) j) (cum_nonneg (trim_nonneg hx) j))
      (trim_nonneg hx j)
    linarith
  have h₂ : ∑ j ∈ Finset.range m, trim x j ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      exact cum_trim_le_one hx t
  have h₃ := mul_le_mul_of_nonneg_right h₂ hε
  have h₄ := h'.le_value le_rfl m (trim x) (trim_nonneg hx)
  linarith

theorem continuous (j : ℕ) : Continuous (φ j) := by
  refine (LipschitzWith.of_le_add fun X Y => ?_).continuous
  rcases le_total X Y with hXY | hXY
  · have := h.lip j X Y hXY
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hXY)]
  · exact (h.anti j hXY).trans (le_add_of_nonneg_right dist_nonneg)

/-- The best value is attained by a list of total weight at most one. -/
theorem attained (r : ℕ) : ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, cum x j ≤ 1) ∧
    score φ r x = listValue φ r := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous fun x : ℕ → ℝ => score φ r x := by
    unfold score cum
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul
      ((h.continuous j).comp (continuous_finsetSum _ fun i _ => continuous_apply i))
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    hc.continuousOn
  have hx₀ : ∀ j, 0 ≤ x j := fun j => (hx j trivial).1
  have hv : listValue φ r = score φ r x := by
    refine le_antisymm (value_le fun y hy => (h.score_trim r hy).trans ?_) (h.le_value le_rfl r x hx₀)
    exact hmax fun j _ => ⟨trim_nonneg hy j, (le_cum (trim_nonneg hy) j).trans (cum_trim_le_one hy j)⟩
  exact ⟨trim x, trim_nonneg hx₀, cum_trim_le_one hx₀, le_antisymm
    (h.le_value le_rfl r _ (trim_nonneg hx₀)) (hv.trans_le (h.score_trim r hx₀))⟩

end Reward

section
variable {Λ : Type*} [Fintype Λ] [Nonempty Λ]

/-- **Stationarity of the best list.** With one maximizing domain for each step, the rewards before
and after subtracting the weight already placed are `2 V` and `V`. -/
theorem list_maximizer {g : Λ → ℕ → ℝ} {d : Λ → ℝ} (hg₀ : ∀ l j, 0 ≤ g l j)
    (hg₁ : ∀ l j, g l j ≤ 1) (hg : ∀ l j, g l (j + 1) ≤ g l j) (hd : ∀ l, d l ≤ 1) (r : ℕ) :
    ∃ (x : ℕ → ℝ) (l : ℕ → Λ), (∀ j, 0 ≤ x j) ∧ (∀ j, cum x j ≤ 1) ∧
      ∑ j ∈ Finset.range r, g (l j) j * x j * d (l j) = 2 * listValue (manyReward g d) r ∧
      ∑ j ∈ Finset.range r, g (l j) j * x j * cum x j = listValue (manyReward g d) r := by
  classical
  have h := manyReward_reward hg₀ hg₁ hg hd
  obtain ⟨x, hx, hxc, hV⟩ := h.attained r
  set V := listValue (manyReward g d) r with hVdef
  choose l hl using fun j : ℕ => manyReward_attained g d j (cum x j)
  let z : ℕ → ℝ := fun j => if cum x j < d (l j) then x j else 0
  have hz : ∀ j, 0 ≤ z j := fun j => by simp only [z]; split_ifs; exacts [hx j, le_rfl]
  have hzx : ∀ j, cum z j ≤ cum x j := fun j => Finset.sum_le_sum fun i _ => by
    simp only [z]; split_ifs; exacts [le_rfl, hx i]
  set A := ∑ j ∈ Finset.range r, g (l j) j * z j * d (l j) with hA
  set Q := ∑ j ∈ Finset.range r, g (l j) j * z j * cum z j with hQ
  have hAQ : V ≤ A - Q := by
    rw [← hV, hA, hQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hl j, capReward]
    by_cases hj : cum x j < d (l j)
    · have hzj : z j = x j := if_pos hj
      rw [max_eq_left (by linarith), hzj]
      have := mul_le_mul_of_nonneg_left (hzx j) (mul_nonneg (hg₀ (l j) j) (hx j))
      linarith
    · have hzj : z j = 0 := if_neg hj
      rw [max_eq_right (by linarith), hzj]
      simp
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hg₀ _ _) (hz j)) (cum_nonneg hz j)
  have h₂ : ∀ t : ℝ, 0 ≤ t → t * A - t ^ 2 * Q ≤ V := by
    intro t ht
    refine le_trans ?_ (h.le_value le_rfl r (fun j => t * z j) fun j => mul_nonneg ht (hz j))
    rw [hA, hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h₃ : cum (fun j => t * z j) j = t * cum z j := by simp only [cum, Finset.mul_sum]
    rw [h₃]
    have h₄ := manyReward_ge g d (l j) j (t * cum z j)
    have h₅ := mul_le_mul_of_nonneg_left (le_max_left (d (l j) - t * cum z j) 0) (hg₀ (l j) j)
    have h₆ := mul_le_mul_of_nonneg_left (h₅.trans h₄) (mul_nonneg ht (hz j))
    linarith
  have h₁ : A - Q = V := le_antisymm (by have := h₂ 1 zero_le_one; linarith) hAQ
  have h₃ : A = 2 * Q := by
    rcases hQ0.eq_or_lt with h0 | hp
    · have := h₂ 2 two_pos.le
      have h5 := h₂ 0 le_rfl
      rw [← h0] at this h5 h₁ ⊢
      linarith
    · have hA0 : 0 ≤ A := by
        have : 0 ≤ V := h.value_nonneg le_rfl r
        linarith
      have h := h₂ (A / (2 * Q)) (div_nonneg hA0 (by linarith))
      have h₄ : A / (2 * Q) * A - (A / (2 * Q)) ^ 2 * Q = A ^ 2 / (4 * Q) := by
        field_simp; ring
      rw [h₄, div_le_iff₀ (by linarith), ← h₁] at h
      have : (A - 2 * Q) ^ 2 ≤ 0 := by linarith
      have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
      linarith
  exact ⟨z, l, hz, fun j => (hzx j).trans (hxc j), by linarith, by linarith⟩

variable {a : Λ → ℕ → ℝ} {d α β : Λ → ℝ}

omit [Fintype Λ] [Nonempty Λ] in
theorem blend_mul {α ρ : ℝ} (hα : 0 < α) : α * blend α ρ = α * (1 - ρ) + ρ := by
  unfold blend; field_simp

/-- Rewards change little when the baselines do. -/
theorem mixReward_close (h : Mixed a d α) {ρ σ ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ l, 1 / blend (β l) σ ≤ 1 / blend (α l) ρ + ε) (j : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    mixReward a d β σ j X ≤ mixReward a d α ρ j X + ε := by
  obtain ⟨l, hl⟩ := manyReward_attained (mixCap a β σ) d j X
  rw [mixReward, hl]
  refine le_trans ?_ (add_le_add (manyReward_ge (mixCap a α ρ) d l j X) le_rfl)
  have hp := h.scales.pos l (Nat.succ_pos j)
  have h₁ : 1 / a l (j + 1) ≤ 1 := (div_le_one hp).mpr (h.scales.one_le l (Nat.succ_pos j))
  have h₀ : 0 ≤ 1 / a l (j + 1) := (one_div_pos.mpr hp).le
  have hM : max (d l - X) 0 ≤ 1 := max_le (by linarith [h.le_one l]) zero_le_one
  have hM₀ : 0 ≤ max (d l - X) 0 := le_max_right _ _
  have h₂ : mixCap a β σ l j ≤ mixCap a α ρ l j + ε := by
    unfold mixCap
    rw [div_eq_mul_one_div _ (blend (β l) σ), div_eq_mul_one_div _ (blend (α l) ρ)]
    have h₃ := mul_le_mul_of_nonneg_left (hb l) h₀
    have h₄ := mul_le_mul_of_nonneg_right h₁ hε
    linarith
  have h₅ := mul_le_mul_of_nonneg_right h₂ hM₀
  have h₆ := mul_le_mul_of_nonneg_left hM hε
  unfold capReward
  linarith

/-- **A small change of the ratios.** The value of the program is stable, uniformly in the family. -/
theorem mixValue_close (h : Mixed a d α) (h' : Mixed a d β) {δ : ℝ}
    (hδ : 0 ≤ δ) (hβ : ∀ l, β l ≤ α l + δ) (m : ℕ) :
    mixValue a d β m ≤ mixValue a d α m + √δ := by
  have hs := Real.sqrt_nonneg δ
  have hW := h.value_nonneg m
  refine Mixed.value_le fun ρ hρ => ?_
  have hR := h.reward hρ
  have hR' := h'.reward hρ
  rcases le_or_gt (√δ) ρ with hc | hc
  · have hb : ∀ l, 1 / blend (β l) ρ ≤ 1 / blend (α l) ρ + √δ := by
      intro l
      have hα := h.ratio_pos l
      have hβ' := h'.ratio_pos l
      have b₁ := zero_lt_one.trans_le (one_le_blend hα (h.ratio_le l) hρ.1)
      have b₂ := zero_lt_one.trans_le (one_le_blend hβ' (h'.ratio_le l) hρ.1)
      have e₁ := blend_mul (ρ := ρ) hα
      have e₂ := blend_mul (ρ := ρ) hβ'
      have p₁ : ρ ≤ α l * blend (α l) ρ := by
        rw [e₁]; linarith [mul_nonneg hα.le (sub_nonneg.mpr hρ.2)]
      have p₂ : ρ ≤ β l * blend (β l) ρ := by
        rw [e₂]; linarith [mul_nonneg hβ'.le (sub_nonneg.mpr hρ.2)]
      rw [← sub_le_iff_le_add', div_sub_div _ _ b₂.ne' b₁.ne', div_le_iff₀ (mul_pos b₂ b₁)]
      have e₃ : (α l * β l) * (1 * blend (α l) ρ - blend (β l) ρ * 1) = ρ * (β l - α l) := by
        calc _ = β l * (α l * blend (α l) ρ) - α l * (β l * blend (β l) ρ) := by ring
          _ = _ := by rw [e₁, e₂]; ring
      have hq : √δ * √δ = δ := Real.mul_self_sqrt hδ
      have h₁ : ρ * (β l - α l) ≤ (α l * β l) * (√δ * (blend (β l) ρ * blend (α l) ρ)) := by
        have h₂ : ρ * (β l - α l) ≤ ρ * (√δ * √δ) :=
          mul_le_mul_of_nonneg_left (by rw [hq]; linarith [hβ l]) hρ.1
        have h₃ : ρ * (√δ * √δ) ≤ √δ * (ρ * ρ) := by
          have := mul_le_mul_of_nonneg_left hc (mul_nonneg hs hρ.1)
          linarith
        have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul p₁ p₂ hρ.1 (hρ.1.trans p₁)) hs
        linarith
      rw [← e₃] at h₁
      exact le_of_mul_le_mul_left h₁ (mul_pos hα hβ')
    have h₁ := hR'.value_close hR hs (mixReward_close h hs hb) m
    have h₂ := hR'.skip.value_close hR.skip hs
      (fun j X hX => mixReward_close h hs hb (j + 1) X hX) (m - 1)
    refine le_trans ?_ (add_le_add (h.at_le hρ m) le_rfl)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hρ.1
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hρ.2)
    unfold mixAt
    linarith
  · have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hR₀ := h.reward h0
    have hb : ∀ l, 1 / blend (β l) ρ ≤ 1 / blend (α l) 0 + 0 := by
      intro l
      have : blend (α l) 0 = 1 := by simp [blend]
      rw [this, add_zero]
      exact one_div_le_one_div_of_le one_pos (one_le_blend (h'.ratio_pos l) (h'.ratio_le l) hρ.1)
    have h₂ := hR'.skip.value_close hR₀.skip le_rfl
      (fun j X hX => mixReward_close h le_rfl hb (j + 1) X hX) (m - 1)
    have h₃ := h.at_le h0 m
    unfold mixAt at h₃ ⊢
    have h₄ := mul_le_mul_of_nonneg_left (hR'.value_le_half le_rfl m) hρ.1
    have h₅ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hρ.2)
    have h₆ := mul_nonneg hρ.1 (hR₀.skip.value_nonneg le_rfl (m - 1))
    linarith

/-- **Rational shares suffice.** -/
theorem exists_share (h : Mixed a d α) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ c M : ℕ, 0 < M ∧ c ≤ M ∧ mixValue a d α m - η ≤ mixAt a d α m (c / M) := by
  obtain ⟨_, ⟨ρ, hρ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ : (mixAt a d α m '' Set.Icc 0 1).Nonempty)
    (show mixValue a d α m - η / 2 < sSup (mixAt a d α m '' Set.Icc 0 1) by
      unfold mixValue; linarith)
  set C : ℝ := 1 + ∑ l, 1 / α l with hC
  have hα₀ : ∀ l, 0 ≤ 1 / α l := fun l => (one_div_pos.mpr (h.ratio_pos l)).le
  have hCl : ∀ l, 1 / α l ≤ C := fun l => by
    have := Finset.single_le_sum (fun l _ => hα₀ l) (Finset.mem_univ l)
    linarith
  have hC₁ : 1 ≤ C := by linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hα₀ l]
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * C / η)
  have hM₀ : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
  rw [div_lt_iff₀ hη] at hM
  set c := ⌊ρ * M⌋₊ with hc
  have hc₁ : (c:ℝ) ≤ ρ * M := Nat.floor_le (mul_nonneg hρ.1 hM₀.le)
  have hc₂ : ρ * M < c + 1 := Nat.lt_floor_add_one _
  have hcM : c ≤ M := by
    have : (c:ℝ) ≤ M := hc₁.trans (mul_le_of_le_one_left hM₀.le hρ.2)
    exact_mod_cast this
  refine ⟨c, M, by exact_mod_cast hM₀, hcM, ?_⟩
  set τ : ℝ := c / M with hτ
  have hτ₁ : τ ≤ ρ := by rw [hτ, div_le_iff₀ hM₀]; exact hc₁
  have hτ₂ : ρ - τ ≤ 1 / M := by
    rw [hτ, le_div_iff₀ hM₀, sub_mul, div_mul_cancel₀ _ hM₀.ne']; linarith
  have hτ₀ : τ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, hτ₁.trans hρ.2⟩
  have hε : 0 ≤ C * (1 / M) := by positivity
  have hb : ∀ l, 1 / blend (α l) ρ ≤ 1 / blend (α l) τ + C * (1 / M) := by
    intro l
    have b₁ := one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1
    have b₂ := one_le_blend (h.ratio_pos l) (h.ratio_le l) hτ₀.1
    have hmono : blend (α l) τ ≤ blend (α l) ρ := by
      have h₁ : 1 ≤ 1 / α l := by
        rw [le_div_iff₀ (h.ratio_pos l), one_mul]; exact h.ratio_le l
      have h₂ := mul_nonneg (sub_nonneg.mpr hτ₁) (sub_nonneg.mpr h₁)
      have h₃ : blend (α l) ρ - blend (α l) τ = (ρ - τ) * (1 / α l - 1) := by unfold blend; ring
      linarith
    exact (one_div_le_one_div_of_le (by linarith) hmono).trans (le_add_of_nonneg_right hε)
  have hR := h.reward hρ
  have hR' := h.reward hτ₀
  have h₁ := hR.value_close hR' hε (mixReward_close h hε hb) m
  have h₂ := hR.skip.value_close hR'.skip hε
    (fun j X hX => mixReward_close h hε hb (j + 1) X hX) (m - 1)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hρ.1
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hρ.2)
  have h₅ : C * (1 / M) ≤ η / 4 := by
    rw [mul_one_div, div_le_iff₀ hM₀]; linarith
  have h₆ : 1 / (M:ℝ) ≤ C * (1 / M) := le_mul_of_one_le_left (by positivity) hC₁
  have v₁ := hR'.value_le_half le_rfl m
  have v₂ := hR'.skip.value_nonneg le_rfl (m - 1)
  have h₇ := mul_le_mul hτ₂ v₁ (hR'.value_nonneg le_rfl m) (by positivity)
  have h₈ := mul_nonneg (sub_nonneg.mpr hτ₁) v₂
  unfold mixAt at hlt ⊢
  linarith

end

end Voting
