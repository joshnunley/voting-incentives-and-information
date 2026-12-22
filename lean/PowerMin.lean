import PowerFrontier

/-! # The least limiting price is attained, and its value for one norm -/

noncomputable section
open Filter Topology
namespace Voting

theorem powerTerm_continuous {β c : ℝ} : ContinuousOn (powerTerm β c) (Set.Ioi 0) := by
  unfold powerTerm
  split_ifs with h
  · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun B hB => by
      have : (0:ℝ) < B := hB
      exact (by positivity : (0:ℝ) < 8 * B).ne'
  · by_cases hd : 2 * (1 - β) * (2 - β) * (3 - β) = 0
    · simp only [hd, zero_mul, div_zero]; exact continuousOn_const
    refine continuousOn_const.div (continuousOn_const.mul
      (continuousOn_id.rpow_const fun B hB => Or.inl (ne_of_gt hB))) fun B hB => ?_
    exact mul_ne_zero hd (Real.rpow_pos_of_pos hB _).ne'

/-- Near zero a price term is at least a multiple of `1 / B`. -/
theorem powerTerm_large {β c : ℝ} (hβ : β ≤ 1) (hc : 0 < c) :
    ∃ K, 0 < K ∧ ∀ B, 0 < B → B ≤ 1 → K / B ≤ powerTerm β c B := by
  unfold powerTerm
  split_ifs with h
  · refine ⟨c ^ 2 / 8, by positivity, fun B hB _ => le_of_eq (by field_simp)⟩
  · have h₁ : 0 < 1 - β := by have := lt_of_le_of_ne hβ h; linarith
    have h₂ : 0 < 2 - β := by linarith
    have h₃ : 0 < 3 - β := by linarith
    refine ⟨c ^ (3 - β) / (2 * (1 - β) * (2 - β) * (3 - β)), by positivity, fun B hB hB₁ => ?_⟩
    rw [div_div]
    have : B ^ (2 - β) ≤ B := by
      have := Real.rpow_le_rpow_of_exponent_ge hB hB₁ (by linarith : 1 ≤ 2 - β)
      rwa [Real.rpow_one] at this
    gcongr

theorem powerTerm_scale {β c θ B : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1) (hc : 0 < c) (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (hB : 0 < B) : θ ^ 3 * powerTerm β c B ≤ powerTerm β (θ * c) B := by
  have h₀ := powerTerm_nonneg hβ hc hB
  have key : ∀ x : ℝ, x ≤ 3 → θ ^ 3 ≤ θ ^ x := fun x hx => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hθ hθ₁ (by push_cast; exact hx)
  have h₁ : powerTerm β (θ * c) B = θ ^ (if β = 1 then (2:ℝ) else 3 - β) * powerTerm β c B := by
    unfold powerTerm
    split_ifs with h
    · rw [Real.rpow_two]; ring
    · rw [Real.mul_rpow hθ.le hc.le]; ring
  rw [h₁]
  refine mul_le_mul_of_nonneg_right (key _ ?_) h₀
  split_ifs <;> linarith

section
variable {L : Type} [Fintype L] {β c : L → ℝ}

theorem powerLimit_scale (hβ₀ : ∀ l, 0 ≤ β l) (hβ : ∀ l, β l ≤ 1) (hc : ∀ l, 0 < c l) {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) : θ ^ 3 * powerLimit β c ≤ powerLimit β fun l => θ * c l := by
  refine le_powerLimit fun B hB => ?_
  calc θ ^ 3 * powerLimit β c ≤ θ ^ 3 * (B + ∑ l, powerTerm (β l) (c l) B) :=
        mul_le_mul_of_nonneg_left (powerLimit_le hβ hc hB) (by positivity)
    _ = θ ^ 3 * B + ∑ l, θ ^ 3 * powerTerm (β l) (c l) B := by rw [mul_add, Finset.mul_sum]
    _ ≤ B + ∑ l, powerTerm (β l) (θ * c l) B := by
        refine add_le_add ?_ (Finset.sum_le_sum fun l _ =>
          powerTerm_scale (hβ₀ l) (hβ l) (hc l) hθ hθ₁ hB)
        have : θ ^ 3 ≤ 1 := pow_le_one₀ hθ.le hθ₁
        nlinarith

theorem powerLimit_attained [Nonempty L] (hβ : ∀ l, β l ≤ 1) (hc : ∀ l, 0 < c l) :
    ∃ B, 0 < B ∧ powerLimit β c = B + ∑ l, powerTerm (β l) (c l) B := by
  set g : ℝ → ℝ := fun B => B + ∑ l, powerTerm (β l) (c l) B with hg
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_id.add (continuousOn_finsetSum _ fun l _ => powerTerm_continuous)
  have hnn : ∀ B, 0 < B → ∀ l, 0 ≤ powerTerm (β l) (c l) B := fun B hB l =>
    powerTerm_nonneg (hβ l) (hc l) hB
  obtain ⟨l₀⟩ := (inferInstance : Nonempty L)
  obtain ⟨K, hK, hKB⟩ := powerTerm_large (hβ l₀) (hc l₀)
  have hg₁ : 1 ≤ g 1 := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hnn 1 one_pos l)
  set b := min 1 (K / g 1) with hb
  have hb₀ : 0 < b := lt_min one_pos (by positivity)
  have hb₁ : b ≤ 1 := min_le_left _ _
  obtain ⟨B, hB, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc b (g 1))
    ⟨1, hb₁, hg₁⟩ (hcont.mono fun B hB => hb₀.trans_le hB.1)
  have hBpos : 0 < B := hb₀.trans_le hB.1
  refine ⟨B, hBpos, le_antisymm (powerLimit_le hβ hc hBpos) (le_powerLimit fun B' hB' => ?_)⟩
  have h₁ : g B ≤ g 1 := hmin (show (1:ℝ) ∈ Set.Icc b (g 1) from ⟨hb₁, hg₁⟩)
  by_cases h₂ : b ≤ B'
  · by_cases h₃ : B' ≤ g 1
    · exact hmin (show B' ∈ Set.Icc b (g 1) from ⟨h₂, h₃⟩)
    · push Not at h₃
      refine h₁.trans (h₃.le.trans ?_)
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hnn B' hB' l)
  · push Not at h₂
    refine h₁.trans ?_
    have h₃ : g 1 ≤ K / B' := by
      rw [le_div_iff₀ hB', ← le_div_iff₀' (by linarith)]
      exact h₂.le.trans (min_le_right _ _)
    refine h₃.trans ((hKB B' hB' (h₂.le.trans hb₁)).trans ?_)
    refine (Finset.single_le_sum (f := fun l => powerTerm (β l) (c l) B') (fun l _ => hnn B' hB' l)
      (Finset.mem_univ l₀)).trans (le_add_of_nonneg_left hB'.le)

/-- If slightly smaller targets have limiting cost at most one, so do the targets. -/
theorem powerLimit_closed [Nonempty L] (hβ₀ : ∀ l, 0 ≤ β l) (hβ : ∀ l, β l ≤ 1)
    (hc : ∀ l, 0 < c l) (h : ∀ θ : ℝ, 0 < θ → θ < 1 → powerLimit β (fun l => θ * c l) ≤ 1) :
    ∃ B, 0 < B ∧ B + ∑ l, powerTerm (β l) (c l) B ≤ 1 := by
  obtain ⟨B, hB, he⟩ := powerLimit_attained hβ hc
  refine ⟨B, hB, he ▸ ?_⟩
  have h₁ : Tendsto (fun θ : ℝ => θ ^ 3 * powerLimit β c) (𝓝[<] 1) (𝓝 (1 ^ 3 * powerLimit β c)) :=
    (((continuous_id.pow 3).mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul] at h₁
  refine le_of_tendsto h₁ ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with θ hθ
  exact (powerLimit_scale hβ₀ hβ hc hθ.1 hθ.2.le).trans (h θ hθ.1 hθ.2)

end

/-- The integral in the paper's power-norm corollary. -/
def powerI (β : ℝ) : ℝ := 1 / (2 * (1 - β) * (2 - β) * (3 - β))

/-- The largest attainable coefficient for one power norm with exponent below one. -/
def powerBest (β : ℝ) : ℝ :=
  ((2 - β) ^ (2 - β) / (powerI β * (3 - β) ^ (3 - β))) ^ (1 / (3 - β))

theorem powerI_pos {β : ℝ} (hβ : β < 1) : 0 < powerI β := by
  have h₁ : 0 < 1 - β := by linarith
  have h₂ : 0 < 2 - β := by linarith
  have h₃ : 0 < 3 - β := by linarith
  unfold powerI
  positivity

theorem powerBest_pos {β : ℝ} (hβ : β < 1) : 0 < powerBest β := by
  have h₂ : 0 < 2 - β := by linarith
  have h₃ : 0 < 3 - β := by linarith
  have := powerI_pos hβ
  unfold powerBest
  positivity

theorem powerTerm_eq {β c B : ℝ} (hβ : β < 1) :
    powerTerm β c B = powerI β * (c ^ (3 - β) / B ^ (2 - β)) := by
  rw [powerTerm, if_neg hβ.ne, powerI, div_mul_div_comm, one_mul]

/-- The attaining mass of the uniform lottery is `(2 - β) / (3 - β)`. -/
theorem powerBest_value {β : ℝ} (hβ : β < 1) :
    (2 - β) / (3 - β) + powerTerm β (powerBest β) ((2 - β) / (3 - β)) = 1 := by
  have h₂ : 0 < 2 - β := by linarith
  have h₃ : 0 < 3 - β := by linarith
  have hI := powerI_pos hβ
  rw [powerTerm_eq hβ, powerBest, ← Real.rpow_mul (by positivity), one_div_mul_cancel h₃.ne',
    Real.rpow_one, Real.div_rpow h₂.le h₃.le]
  have e : (3 - β) ^ (3 - β) = (3 - β) ^ (2 - β) * (3 - β) := by
    rw [← Real.rpow_add_one h₃.ne']; congr 1; ring
  have h₄ : (2 - β) ^ (2 - β) ≠ 0 := (Real.rpow_pos_of_pos h₂ _).ne'
  have h₅ : (3 - β) ^ (2 - β) ≠ 0 := (Real.rpow_pos_of_pos h₃ _).ne'
  rw [e]
  field_simp
  ring

/-- At the best coefficient every split costs at least one. -/
theorem powerBest_least {β B : ℝ} (hβ : β < 1) (hB : 0 < B) :
    1 ≤ B + powerTerm β (powerBest β) B := by
  have h₂ : 0 < 2 - β := by linarith
  have h₃ : 0 < 3 - β := by linarith
  have hI := powerI_pos hβ
  set b := (2 - β) / (3 - β) with hb
  have hb₀ : 0 < b := by positivity
  have h₁ := powerBest_value hβ
  rw [← hb, powerTerm_eq hβ] at h₁
  rw [powerTerm_eq hβ]
  have hbr : 0 < b ^ (2 - β) := Real.rpow_pos_of_pos hb₀ _
  have hBr : 0 < B ^ (2 - β) := Real.rpow_pos_of_pos hB _
  -- Bernoulli at the ratio of the two splits
  have h₄ := one_add_mul_self_le_rpow_one_add (s := b / B - 1) (by
    have : 0 < b / B := by positivity
    linarith) (by linarith : 1 ≤ 2 - β)
  rw [add_sub_cancel, Real.div_rpow hb₀.le hB.le] at h₄
  set X := powerI β * (powerBest β ^ (3 - β) / b ^ (2 - β)) with hX
  have hX₁ : X = 1 / (3 - β) := by
    have : b = 1 - 1 / (3 - β) := by rw [hb]; field_simp; ring
    linarith
  have h₅ : powerI β * (powerBest β ^ (3 - β) / B ^ (2 - β)) = X * (b ^ (2 - β) / B ^ (2 - β)) := by
    rw [hX]; field_simp
  rw [h₅, hX₁]
  have h₆ : 1 / (3 - β) * (1 + (2 - β) * (b / B - 1)) ≤
      1 / (3 - β) * (b ^ (2 - β) / B ^ (2 - β)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
  have h₇ : 0 ≤ (B - b) ^ 2 / B := by positivity
  have h₈ : B + 1 / (3 - β) * (1 + (2 - β) * (b / B - 1)) = 1 + (B - b) ^ 2 / B := by
    have : (2 - β) = b * (3 - β) := by rw [hb]; field_simp
    have h₉ : 1 / (3 - β) = 1 - b := by rw [hb]; field_simp; ring
    have h₁₀ : 1 / (3 - β) * (1 + (2 - β) * (b / B - 1)) = 1 / (3 - β) + b * (b / B - 1) := by
      rw [this]; field_simp
    rw [h₁₀, h₉]
    field_simp
    ring
  linarith

/-- The least limiting cost of a single norm is the reciprocal of its best coefficient. -/
theorem powerLimit_single {β : ℝ} (hβ : β < 1) :
    powerLimit (fun _ : Unit => β) (fun _ => 1) = 1 / powerBest β := by
  have hp := powerBest_pos hβ
  have h₂ : 0 < 2 - β := by linarith
  have h₃ : 0 < 3 - β := by linarith
  -- homogeneity in the split and the target
  have hom : ∀ c B : ℝ, 0 < c → 0 < B → B + powerTerm β 1 B =
      (c * B + powerTerm β c (c * B)) / c := by
    intro c B hc hB
    rw [powerTerm_eq hβ, powerTerm_eq hβ, Real.one_rpow, Real.mul_rpow hc.le hB.le]
    have e : c ^ (3 - β) = c ^ (2 - β) * c := by
      rw [← Real.rpow_add_one hc.ne']; congr 1; ring
    have : c ^ (2 - β) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have : B ^ (2 - β) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    rw [e]
    field_simp
  refine le_antisymm ?_ (le_powerLimit fun B hB => ?_)
  · have h₁ := powerLimit_le (β := fun _ : Unit => β) (c := fun _ => 1) (fun _ => hβ.le)
      (fun _ => one_pos) (B := (2 - β) / (3 - β) / powerBest β) (by positivity)
    refine h₁.trans (le_of_eq ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hom _ _ hp (by positivity), mul_div_cancel₀ _ hp.ne', powerBest_value hβ]
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hom _ _ hp hB]
    exact div_le_div_of_nonneg_right (powerBest_least hβ (by positivity)) hp.le

/-- For exponent one the least limiting cost is `1 / √2`. -/
theorem powerLimit_harmonic : powerLimit (fun _ : Unit => (1:ℝ)) (fun _ => 1) = 1 / √2 := by
  have h₂ : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √(2:ℝ) := by positivity
  refine le_antisymm ?_ (le_powerLimit fun B hB => ?_)
  · refine (powerLimit_le (fun _ => le_rfl) (fun _ => one_pos) (B := √2 / 4)
      (by positivity)).trans (le_of_eq ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton, powerTerm, if_true]
    field_simp
    nlinarith
  · simp only [Finset.univ_unique, Finset.sum_singleton, powerTerm, if_true]
    rw [div_le_iff₀ hs, add_mul, div_mul_eq_mul_div, one_pow, one_mul, ← sub_nonneg]
    have : B * √2 + √2 / (8 * B) - 1 = √2 / B * (B - √2 / 4) ^ 2 := by
      field_simp
      nlinarith
    rw [this]
    positivity

theorem powerBest_zero : 1 / powerBest 0 = (9 / 16 : ℝ) ^ (1 / 3 : ℝ) := by
  unfold powerBest powerI
  rw [one_div, ← Real.inv_rpow (by positivity)]
  congr 1
  · norm_num
  · norm_num

end Voting
