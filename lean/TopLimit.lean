import TopValue

/-! # Normalizing the top of the ballot (Corollary 23) -/

noncomputable section
open Finset Filter Topology
namespace Voting

section
variable {k R : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
  (hk : Tendsto (fun m : ℕ => (k m : ℝ) / √(m:ℝ)) atTop (𝓝 ρ)) (hR : Tendsto R atTop atTop)
include hρ hk

/-- The cutoff grows without bound and stays below `m`. -/
theorem cut_facts : Tendsto k atTop atTop ∧ ∀ᶠ m in atTop, 1 ≤ k m ∧ k m < m := by
  have h₁ : Tendsto k atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine (hk.pos_mul_atTop hρ sqrt_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  refine ⟨h₁, ?_⟩
  filter_upwards [h₁.eventually_ge_atTop 1, hk.eventually (gt_mem_nhds (show ρ < ρ + 1 by linarith)),
    sqrt_tendsto.eventually_ge_atTop (ρ + 1), eventually_gt_atTop 0] with m a₁ a₂ a₃ a₄
  refine ⟨a₁, ?_⟩
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast a₄)
  rw [div_lt_iff₀ hs] at a₂
  have h₂ := mul_le_mul_of_nonneg_right a₃ hs.le
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h₂
  exact_mod_cast a₂.trans_le h₂

theorem top_value_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, oneValue m (R m) (topHigh (k m)) (topLow (k m)) 1 ≤ topConst ρ + ε := by
  obtain ⟨h₁, h₂⟩ := cut_facts hρ hk
  obtain ⟨u, hu, he⟩ := topConst_attained hρ
  set η := u * (ε / 2) with hη
  have hη₀ : 0 < η := mul_pos hu (half_pos hε)
  set u' := u + ε / 2 with hu'
  have huu : u < u' := by linarith
  set t := (topMax (u / ρ) + η) / u with ht
  have ht₀ : 0 < t := div_pos (add_pos (topMax_pos _) hη₀) hu
  have hratio : ρ < u' * ρ / u := by
    rw [lt_div_iff₀ hu]; linarith [mul_lt_mul_of_pos_right huu hρ]
  have hc : 0 < u * (η / 2) := by positivity
  filter_upwards [h₂, eventually_ge_atTop 2, hk.eventually (gt_mem_nhds hratio),
    (tendsto_natCast_atTop_atTop.comp h₁).eventually_ge_atTop (2 / η),
    sqrt_tendsto.eventually_ge_atTop (2 / η / (u * (η / 2)))] with m a₁ a₂ a₃ a₄ a₅
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have hKR : (0:ℝ) < k m := by exact_mod_cast a₁.1
  have b₁ : topMax (u / ρ) + η ≤ u * t := (mul_div_cancel₀ _ hu.ne').ge
  have b₂ : u * k m ≤ u' * ρ * √(m:ℝ) := by
    rw [div_lt_div_iff₀ hs hu] at a₃; linarith
  have b₃ : 1 / (k m : ℝ) ≤ η / 2 := by
    change 2 / η ≤ (k m : ℝ) at a₄
    rw [div_le_iff₀ hη₀] at a₄
    rw [div_le_iff₀ hKR]; linarith
  have b₄ : 1 / (u * (η / 2) * √(m:ℝ)) ≤ η / 2 := by
    rw [div_le_iff₀ hc, div_le_iff₀ hη₀] at a₅
    rw [div_le_iff₀ (by positivity)]; linarith
  have h := top_upper (R := R m) a₁.1 a₁.2.le a₂ ht₀ hu huu.le hη₀ hρ b₁ b₂ b₃ b₄
  refine (oneValue_le (top_caps a₁.1 a₁.2.le) a₂ ht₀).trans (h.trans (le_of_eq ?_))
  rw [← he, ht, hu', hη]
  unfold headPrice
  field_simp
  ring

include hR in
theorem top_value_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, topConst ρ - ε ≤ oneValue m (R m) (topHigh (k m)) (topLow (k m)) 1 := by
  have hD := second_pos
  set δ := min (ε / 2) 1 with hδ
  have hδ₀ : 0 < δ := lt_min (half_pos hε) one_pos
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  set η := secondConst / 2 * min (ε / 4) 1 with hη
  have hη₀ : 0 < η := mul_pos (half_pos hD) (lt_min (by linarith) one_pos)
  have hη₁ : η ≤ secondConst / 2 := mul_le_of_le_one_right (half_pos hD).le (min_le_right _ _)
  have hη₂ : η ≤ secondConst / 2 * (ε / 4) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (half_pos hD).le
  obtain ⟨h₁, h₂⟩ := cut_facts hρ hk
  -- a fixed length
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : ℕ, secondConst - η / 2 < back recip q 1 ∧ 1 / ((q:ℝ) + 1) < η / 4 :=
    ((second_tendsto.eventually (lt_mem_nhds (by linarith))).and
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (by linarith)))).exists
  have hinv : Tendsto (fun m : ℕ => 1 / δ * |√(m:ℝ) / k m - 1 / ρ|) atTop (𝓝 0) := by
    have e₁ : Tendsto (fun m : ℕ => √(m:ℝ) / k m) atTop (𝓝 (1 / ρ)) := by
      have := hk.inv₀ hρ.ne'
      rw [← one_div] at this
      exact this.congr fun m => inv_div _ _
    have e₂ := ((e₁.sub_const (1 / ρ)).abs).const_mul (1 / δ)
    rwa [sub_self, abs_zero, mul_zero] at e₂
  have hs₂ : Tendsto (fun m : ℕ => 2 / √(m:ℝ)) atTop (𝓝 0) := sqrt_tendsto.const_div_atTop 2
  filter_upwards [h₂, eventually_ge_atTop 2, hR.eventually_ge_atTop (q + 1), h₁.eventually_ge_atTop (q + 1),
    hinv.eventually (gt_mem_nhds (show 0 < η / 4 by linarith)),
    hs₂.eventually (gt_mem_nhds (show 0 < η / 2 by linarith))] with m a₁ a₂ a₃ a₄ a₅ a₆
  have hc := top_caps a₁.1 a₁.2.le
  have hne : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  -- the middle range
  have main : ∀ t, δ ≤ t → topConst ρ - ε / 2 ≤ oneCost m (R m) (topHigh (k m)) (topLow (k m)) 1 t := by
    intro t ht
    have ht₀ := hδ₀.trans_le ht
    have hself := self_le_oneCost (R := R m) hc a₂ ht₀
    rcases le_or_gt t 2 with ht₂ | ht₂
    swap
    · linarith [topConst_two hρ]
    set u := oneCost m (R m) (topHigh (k m)) (topLow (k m)) 1 t - t with hu
    have hu₀ : 0 ≤ u := by linarith
    have hu₁ : u ≤ 1 / δ := by
      have : Nonempty {x // OneList m (R m) x} := ⟨⟨_, oneList_zero⟩⟩
      have h₃ : u = ⨆ x : {x // OneList m (R m) x}, oneGain m (topHigh (k m)) 1 x t /
          oneDen m (topLow (k m)) x t := by rw [hu]; unfold oneCost; ring
      rw [h₃]
      refine ciSup_le fun x => ?_
      exact div_le_div₀ zero_le_one (oneGain_le hc x.2 ht₀.le) hδ₀
        (ht.trans (le_oneDen hc a₂ x.2 ht₀.le))
    obtain ⟨b₁, b₂⟩ := top_lower a₃ a₄ a₁.2 ht₀ ht₂ hρ hu₀ (by linarith)
    have b₃ : u * |√(m:ℝ) / k m - 1 / ρ| ≤ 1 / δ * |√(m:ℝ) / k m - 1 / ρ| :=
      mul_le_mul_of_nonneg_right hu₁ (abs_nonneg _)
    have b₄ : topMax (u / ρ) ≤ u * t + η := max_le (by linarith) (by linarith)
    have b₅ : secondConst / 2 ≤ u * t := by linarith [second_le_max (u / ρ)]
    have hup : 0 < u := pos_of_mul_pos_left (by linarith : 0 < u * t) ht₀.le
    have b₆ : secondConst / 4 ≤ u := by
      have := mul_le_mul_of_nonneg_left ht₂ hu₀
      linarith
    have b₇ : η / u ≤ ε / 2 := by
      rw [div_le_iff₀ hup]
      have := mul_le_mul_of_nonneg_right b₆ (half_pos hε).le
      linarith
    have b₈ : topMax (u / ρ) / u ≤ t + η / u := by
      rw [div_le_iff₀ hup, add_mul, div_mul_cancel₀ _ hup.ne']; linarith
    have b₉ := topConst_le ρ hup
    unfold headPrice at b₉
    linarith
  refine le_ciInf fun t => ?_
  obtain ⟨t, ht⟩ := t
  have ht : 0 < t := ht
  rcases le_or_gt δ t with h₃ | h₃
  · linarith [main t h₃]
  · have h₄ := main δ le_rfl
    have h₅ : oneCost m (R m) (topHigh (k m)) (topLow (k m)) 1 δ - δ ≤
        oneCost m (R m) (topHigh (k m)) (topLow (k m)) 1 t - t := by
      unfold oneCost
      rw [add_sub_cancel_left, add_sub_cancel_left]
      have : Nonempty {x // OneList m (R m) x} := ⟨⟨_, oneList_zero⟩⟩
      refine ciSup_mono (oneCost_bdd hc a₂ ht) fun x => ?_
      have hD₁ := ht.trans_le (le_oneDen hc a₂ x.2 ht.le)
      refine div_le_div₀ (oneGain_nonneg hc x.2 t) ?_ hD₁ ?_
      · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (max_le_max ?_ le_rfl) (hc.g_pos () (Nat.succ_pos j)).le) (x.2.nonneg j)
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃.le
          (by positivity : (0:ℝ) ≤ (j:ℝ) + 1)) (Real.sqrt_nonneg (m:ℝ))
        linarith
      · have : Nonempty (Set.Ico 1 m) := ⟨⟨1, le_rfl, by omega⟩⟩
        refine le_ciInf fun s => (oneDen_le hc s.2.1 s.2.2).trans ?_
        exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right h₃.le
          (Nat.cast_nonneg _)) le_rfl) (hc.a_pos () s.2.1).le
    linarith

include hR in
theorem top_value_tendsto : Tendsto (fun m => oneValue m (R m) (topHigh (k m)) (topLow (k m)) 1) atTop
    (𝓝 (topConst ρ)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [top_value_lower hρ hk hR (half_pos (sub_pos.mpr ha))] with m h
    linarith
  · filter_upwards [top_value_upper (R := R) hρ hk (half_pos (sub_pos.mpr ha))] with m h
    linarith

end

/-- Utilities whose `k` largest values sum to one, with or without a zero last utility. -/
def topDomain (m k : ℕ) (z : Bool) : Domain m := {u | topSum k u = 1 ∧ (z = true → ∃ a, u a = 0)}

/-- **Corollary 23.** The `k` largest utilities sum to one and `k / √m → ρ`. The optimal distortion
divided by `√m` tends to `min_{u > 0} (u + max{D, F(u / ρ)} / u)`. -/
theorem top_norm {k : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ) / √(m:ℝ)) atTop (𝓝 ρ)) (z : ℕ → Bool) :
    Tendsto (fun m => (optimal (topDomain m (k m) (z m))).toReal / √(m:ℝ)) atTop (𝓝 (topConst ρ)) := by
  obtain ⟨hR₁, hR₂⟩ := size_rate
  have hpos : 0 < topConst ρ :=
    (mul_pos two_pos (Real.sqrt_pos.mpr second_pos)).trans_le topConst_ge
  refine leading_value hpos (top_value_tendsto hρ hk hR₁) fun ε hε => ?_
  filter_upwards [one_scenario hR₁ hR₂ hε, (cut_facts hρ hk).2, eventually_gt_atTop 0] with m h h₁ hm
  have h₂ := h ⟨hm.ne'⟩ {topNorm (k m) m h₁.1} (z m) (Set.singleton_nonempty _)
  obtain ⟨h₃, h₄⟩ := top_params h₁.1 h₁.2.le
  have h₅ : anyNorm {topNorm (k m) m h₁.1} (z m) = topDomain m (k m) (z m) := by
    ext u
    simp only [anyNorm, Set.mem_singleton_iff, exists_eq_left]
    rfl
  rw [h₅, scenarioValue, h₃, h₄] at h₂
  exact h₂

/-- The constant is `2 √D = 0.8038967…` precisely for `ρ ≤ ρ_* = 1.9265573…`. -/
theorem top_norm_constant : (∀ ρ : ℝ, 0 < ρ → (topConst ρ = 2 * √secondConst ↔ ρ ≤ critCut)) ∧
    critCut = √secondConst / ((5 - √(112 * secondConst - 7)) / 8) ∧
    (0.8038967 ≤ 2 * √secondConst ∧ 2 * √secondConst ≤ 0.8038968) ∧
    (1.9265573 ≤ critCut ∧ critCut ≤ 1.9265574) ∧ Tendsto topConst atTop (𝓝 kappa) :=
  ⟨fun _ hρ => topConst_eq_iff hρ, rfl, lowConst_num, critCut_num, topConst_tendsto⟩

end Voting

#print axioms Voting.top_norm
#print axioms Voting.top_norm_constant
