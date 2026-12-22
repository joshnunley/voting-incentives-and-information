import GenSingle
import AnyPower

/-! # One scenario -/

noncomputable section
open Finset Filter Topology
open scoped ENNReal
namespace Voting

theorem cost_unit {m : ℕ} (D : Domain m) (f : Rule m) :
    cost (fun _ : Unit => D) (fun _ => 1) f = distortion f D := by
  simp [cost]

/-- The value of the formula for one scenario, for a collection of norms. -/
def scenarioValue {m : ℕ} (R : ℕ) (𝒩 : Set (SymNorm m)) : ℝ :=
  oneValue m R (highest 𝒩) (largest 𝒩) 1

/-- **Theorem 22 for one scenario.** Every voter may use any norm of one collection. -/
theorem one_scenario {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hR' : Tendsto (fun m : ℕ => (R m : ℝ) ^ 2 / √(m:ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (𝒩 : Set (SymNorm m)) (z : Bool), 𝒩.Nonempty →
      ENNReal.ofReal ((scenarioValue (R m) 𝒩 - ε) * √(m:ℝ)) ≤ optimal (anyNorm 𝒩 z) ∧
      optimal (anyNorm 𝒩 z) ≤ ENNReal.ofReal ((scenarioValue (R m) 𝒩 + ε) * √(m:ℝ)) := by
  filter_upwards [arbitrary_norms hR hR' hε, eventually_ge_atTop 2, hR.eventually_ge_atTop 1]
    with m h hm hRm
  intro hz 𝒩 z hne
  obtain ⟨⟨f, hf, h₁⟩, h₂⟩ := h hz Unit ⟨()⟩ (fun _ => 𝒩) (fun _ => z) (fun _ => 1) (fun _ => hne)
    (fun _ => one_pos) fun _ => le_rfl
  have e : normValue (R m) (fun _ : Unit => 𝒩) (fun _ => 1) = scenarioValue (R m) 𝒩 :=
    genValue_one (family_caps (fun _ => hne) (fun _ => one_pos) fun _ => le_rfl) hm hRm
  rw [e] at h₁
  simp only [e, cost_unit] at h₁ h₂
  refine ⟨le_iInf₂ fun f hf => (h₂ f hf).trans (distortion_mono ?_), (iInf₂_le f hf).trans h₁⟩
  rintro u ⟨N, hN, hu⟩
  exact ⟨N, hN, N.flatDomain_subset z hu⟩

/-- Two-sided bounds with a convergent value give the leading constant. -/
theorem leading_value {F : ℕ → ℝ≥0∞} {U : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hU : Tendsto U atTop (𝓝 c))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ENNReal.ofReal ((U m - ε) * √(m:ℝ)) ≤ F m ∧
      F m ≤ ENNReal.ofReal ((U m + ε) * √(m:ℝ))) :
    Tendsto (fun m => (F m).toReal / √(m:ℝ)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  set δ := min (ε / 4) (c / 4) with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) (by linarith)
  have h₁ : δ ≤ ε / 4 := min_le_left _ _
  have h₂ : δ ≤ c / 4 := min_le_right _ _
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((h δ hδ₀).and ((eventually_gt_atTop 0).and
    ((hU.eventually (gt_mem_nhds (show c < c + δ by linarith))).and
      (hU.eventually (lt_mem_nhds (show c - δ < c by linarith))))))
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨⟨h₃, h₄⟩, h₅, h₆, h₇⟩ := hM m hm.le
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h₅)
  have h₈ : F m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₄
  have h₉ := ENNReal.toReal_mono h₈ h₃
  have h₁₀ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₄
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) hs.le)] at h₉ h₁₀
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : c - ε < (F m).toReal / √(m:ℝ) := by
      rw [lt_div_iff₀ hs]
      refine lt_of_lt_of_le ?_ h₉
      exact mul_lt_mul_of_pos_right (by linarith) hs
    linarith
  · have : (F m).toReal / √(m:ℝ) < c + ε := by
      rw [div_lt_iff₀ hs]
      refine lt_of_le_of_lt h₁₀ ?_
      exact mul_lt_mul_of_pos_right (by linarith) hs
    linarith

/-- Growth rates for the size of the optimization. -/
theorem size_rate : Tendsto (fun m : ℕ => ⌊(m:ℝ) ^ (1 / 8 : ℝ)⌋₊) atTop atTop ∧
    Tendsto (fun m : ℕ => (⌊(m:ℝ) ^ (1 / 8 : ℝ)⌋₊ : ℝ) ^ 2 / √(m:ℝ)) atTop (𝓝 0) := by
  refine ⟨tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop), ?_⟩
  have h₁ : Tendsto (fun m : ℕ => (m:ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h₁
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (Real.rpow_nonneg hmR.le (1 / 8 : ℝ))) 2
  have h₄ : ((m:ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (m:ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hmR), Real.sqrt_eq_rpow, ← Real.rpow_add hmR]
  refine h₂.trans (h₄.le.trans (le_of_eq ?_))
  norm_num

/-- The uniform price of a list with full caps. -/
theorem flat_gain (x : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, x j * (1 - mass x (j + 1)) ≤ 1 / 2 - (1 - mass x n) ^ 2 / 2 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have e : mass x (n + 1) = mass x n + x n := sum_range_succ _ _
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    rw [e]
    linarith [sq_nonneg (x n)]

/-- **Every voter may choose her own power.** The sharp distortion is `√(2 m) (1 + o(1))`. -/
theorem own_power (z : ℕ → Bool) :
    Tendsto (fun m => (optimal (anyNorm (Set.range fun p : Powers => powNorm p m) (z m))).toReal /
      √(m:ℝ)) atTop (𝓝 √2) := by
  set R : ℕ → ℕ := fun m => ⌊(m:ℝ) ^ (1 / 8 : ℝ)⌋₊ with hR
  obtain ⟨hR₁, hR₂⟩ := size_rate
  let 𝒬 : ∀ m, Set (SymNorm m) := fun m => Set.range fun p : Powers => powNorm p m
  have hne : ∀ m, (𝒬 m).Nonempty := fun m => ⟨_, ⟨1, le_rfl⟩, rfl⟩
  -- the parameters
  have hg : ∀ {m j : ℕ}, 0 < m → 1 ≤ j → j ≤ m → highest (𝒬 m) j = 1 := fun {m j} hm hj hjm => by
    have : NeZero m := ⟨hm.ne'⟩
    refine le_antisymm (highest_le (hne m) fun N _ => div_le_one_of_le₀
      ((SymNorm.scales fun _ : Unit => N).one_le () hj) (N.prefixNorm_pos hj).le) ?_
    have h := le_highest (𝒩 := 𝒬 m) ⟨⟨∞, le_top⟩, rfl⟩ hj
    rw [powNorm_prefix _ hj hjm] at h
    simpa [powExp] using h
  have ha : ∀ {m j : ℕ}, 0 < m → 1 ≤ j → j ≤ m → largest (𝒬 m) j = j := fun {m j} hm hj hjm => by
    have : NeZero m := ⟨hm.ne'⟩
    refine le_antisymm (largest_le (hne m) fun N _ => (SymNorm.scales fun _ : Unit => N).le_self () hj) ?_
    have h := le_largest (𝒩 := 𝒬 m) ⟨⟨1, le_rfl⟩, rfl⟩ hj
    rw [powNorm_prefix _ hj hjm] at h
    simpa [powExp] using h
  have hcaps : ∀ {m : ℕ}, 0 < m →
      Caps m (fun _ : Unit => highest (𝒬 m)) (fun _ => largest (𝒬 m)) fun _ => 1 := fun {m} hm => by
    have : NeZero m := ⟨hm.ne'⟩
    exact family_caps (𝒩 := fun _ : Unit => 𝒬 m) (fun _ => hne m) (fun _ => one_pos) fun _ => le_rfl
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have h2p : 0 < √2 := Real.sqrt_pos.mpr two_pos
  -- upper bound
  have hup : ∀ {m : ℕ}, 2 ≤ m → scenarioValue (R m) (𝒬 m) ≤ √2 := by
    intro m hm
    have hc := hcaps (show 0 < m by omega)
    have ht : 0 < √2 / 2 := half_pos h2p
    refine (oneValue_le hc hm ht).trans ?_
    unfold oneCost
    have : Nonempty {x // OneList m (R m) x} := ⟨⟨_, oneList_zero⟩⟩
    have h₁ : ⨆ x : {x // OneList m (R m) x}, oneGain m (highest (𝒬 m)) 1 x (√2 / 2) /
        oneDen m (largest (𝒬 m)) x (√2 / 2) ≤ √2 / 2 := by
      refine ciSup_le fun x => ?_
      have hD := le_oneDen hc hm x.2 ht.le
      rw [div_le_iff₀ (ht.trans_le hD)]
      have h₃ : oneGain m (highest (𝒬 m)) 1 x (√2 / 2) ≤ 1 / 2 := by
        refine le_trans (sum_le_sum fun j hj => ?_) ((flat_gain x.1 m).trans
          (by linarith [sq_nonneg (1 - mass x.1 m)]))
        have hj := mem_range.mp hj
        rw [hg (by omega) (Nat.succ_pos j) hj, one_mul]
        refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (x.2.nonneg j)
        · have : 0 ≤ √2 / 2 * (j + 1) / √(m:ℝ) := by positivity
          linarith
        · linarith [(mass_mono x.2.nonneg hj).trans x.2.sum]
      have := mul_le_mul_of_nonneg_left hD ht.le
      linarith
    linarith
  -- lower bound
  have hlow : ∀ {m : ℕ}, 2 ≤ m → 1 ≤ R m → R m + 1 ≤ m →
      √2 - (√2 / R m + (R m + 1) / √(m:ℝ)) ≤ scenarioValue (R m) (𝒬 m) := by
    intro m hm hR₀ hRm
    have hc := hcaps (show 0 < m by omega)
    set r := R m
    have hr : (0:ℝ) < r := by exact_mod_cast hR₀
    have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hR₀
    have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
    let x : ℕ → ℝ := fun j => if 1 ≤ j ∧ j ≤ r then 1 / (r:ℝ) else 0
    have hx₀ : ∀ j, 0 ≤ x j := fun j => by simp only [x]; split_ifs <;> positivity
    have hmass : ∀ j ≤ r, mass x (j + 1) = j / r := by
      intro j hj
      induction j with
      | zero => simp [mass, x]
      | succ j ih =>
        have e : mass x (j + 1 + 1) = mass x (j + 1) + x (j + 1) := sum_range_succ _ _
        rw [e, ih (by omega)]
        have : x (j + 1) = 1 / r := if_pos ⟨by omega, hj⟩
        rw [this]; push_cast; ring
    have hlist : OneList m r x := by
      refine ⟨hx₀, ?_, ?_⟩
      · have e : mass x m = mass x (r + 1) := by
          refine (sum_subset (range_mono hRm) fun j _ hj => if_neg ?_).symm
          rw [mem_range] at hj; omega
        rw [e, hmass r le_rfl, div_self hr.ne']
      · refine (card_le_card (t := Icc 1 r) fun j hj => ?_).trans (by simp)
        rw [mem_filter] at hj
        by_contra hcon
        rw [mem_Icc] at hcon
        exact hj.2 (if_neg hcon)
    have : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
    refine le_ciInf fun t => ?_
    obtain ⟨t, ht⟩ := t
    have ht : 0 < t := ht
    refine le_trans ?_ (le_oneCost hc hm ht hlist)
    have hD : oneDen m (largest (𝒬 m)) x t ≤ t := by
      refine (oneDen_le hc le_rfl (by omega)).trans (le_of_eq ?_)
      unfold onePay
      rw [ha (by omega) le_rfl (by omega)]
      simp [mass, x]
    have hD₀ : 0 < oneDen m (largest (𝒬 m)) x t := ht.trans_le (le_oneDen hc hm hlist ht.le)
    have hG : 1 / 2 * (1 - 1 / r) - t * ((r + 1) / √(m:ℝ)) ≤ oneGain m (highest (𝒬 m)) 1 x t := by
      have h₁ : ∀ i ∈ range r, 1 / (r:ℝ) * (1 - (i + 1) / r - t * ((r + 1) / √(m:ℝ))) ≤
          x (i + 1) * (highest (𝒬 m) (i + 1 + 1) * max (1 - mass x (i + 1 + 1) -
            t * ((i + 1 : ℕ) + 1) / √(m:ℝ)) 0) := by
        intro i hi
        have hi := mem_range.mp hi
        rw [hg (by omega) (Nat.succ_pos _) (by omega), hmass (i + 1) (by omega), one_mul,
          show x (i + 1) = 1 / r from if_pos ⟨by omega, by omega⟩]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (by positivity)
        have h₂ : t * (((i + 1 : ℕ):ℝ) + 1) / √(m:ℝ) ≤ t * ((r + 1) / √(m:ℝ)) := by
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hs.le) ht.le
          have : ((i + 1 : ℕ):ℝ) ≤ r := by exact_mod_cast hi
          linarith
        push_cast at h₂ ⊢
        linarith
      have h₃ : ∑ i ∈ range r, 1 / (r:ℝ) * (1 - (i + 1) / r - t * ((r + 1) / √(m:ℝ))) =
          1 / 2 * (1 - 1 / r) - t * ((r + 1) / √(m:ℝ)) := by
        have h₄ : ∑ i ∈ range r, ((i:ℝ) + 1) = r * (r + 1) / 2 := by
          generalize r = n
          induction n with
          | zero => simp
          | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
        rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← sum_div, h₄, sum_const, sum_const, card_range,
          nsmul_eq_mul, nsmul_eq_mul]
        field_simp
        ring
      rw [← h₃]
      refine (sum_le_sum h₁).trans ?_
      have h₅ := sum_range_succ' (fun j => x j * (highest (𝒬 m) (j + 1) *
        max (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0)) r
      have h₆ : ∑ j ∈ range (r + 1), x j * (highest (𝒬 m) (j + 1) *
          max (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0) ≤ oneGain m (highest (𝒬 m)) 1 x t :=
        sum_le_sum_of_subset_of_nonneg (range_mono hRm) fun j _ _ => mul_nonneg (hx₀ j)
          (mul_nonneg (hc.g_pos () (Nat.succ_pos j)).le (le_max_right _ _))
      refine le_trans (le_of_eq ?_) h₆
      rw [h₅]
      simp [x]
    have hG₀ := oneGain_nonneg hc hlist t
    have h₁ : (1 / 2 * (1 - 1 / r) - t * ((r + 1) / √(m:ℝ))) / t ≤
        oneGain m (highest (𝒬 m)) 1 x t / oneDen m (largest (𝒬 m)) x t :=
      (div_le_div_of_nonneg_right hG ht.le).trans (div_le_div_of_nonneg_left hG₀ hD₀ hD)
    have h₂ : (1 / 2 * (1 - 1 / r) - t * ((r + 1) / √(m:ℝ))) / t =
        1 / 2 * (1 - 1 / r) / t - (r + 1) / √(m:ℝ) := by
      field_simp
    have hc₁ : 0 ≤ 1 - 1 / (r:ℝ) := sub_nonneg.mpr ((div_le_one hr).mpr hr₁)
    have h₃ : √2 * (1 - 1 / r) ≤ t + 1 / 2 * (1 - 1 / r) / t := by
      have h₄ : t + 1 / 2 * (1 - 1 / r) / t = (t ^ 2 + 1 / 2 * (1 - 1 / r)) / t := by field_simp
      rw [h₄, le_div_iff₀ ht]
      have h₅ := sq_nonneg (√2 * t - (1 - 1 / r))
      have h₆ : (√2 * t - (1 - 1 / (r:ℝ))) ^ 2 =
          2 * t ^ 2 - 2 * (√2 * (1 - 1 / r) * t) + (1 - 1 / r) ^ 2 := by
        linear_combination t ^ 2 * h2
      have h₇ : (1 - 1 / (r:ℝ)) ^ 2 ≤ 1 - 1 / r := by
        have h₈ : 1 - 1 / (r:ℝ) ≤ 1 := by have : 0 ≤ 1 / (r:ℝ) := by positivity
                                          linarith
        rw [sq]; exact mul_le_of_le_one_left hc₁ h₈
      linarith
    have h₄ : √2 * (1 - 1 / r) = √2 - √2 / r := by ring
    rw [h₂] at h₁
    linarith
  have hlim : Tendsto (fun m => scenarioValue (R m) (𝒬 m)) atTop (𝓝 √2) := by
    have h₁ : Tendsto (fun m : ℕ => √2 - (√2 / R m + (R m + 1) / √(m:ℝ))) atTop (𝓝 √2) := by
      have h₂ : Tendsto (fun m : ℕ => √2 / (R m : ℝ)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hR₁).const_div_atTop _
      have h₃ : Tendsto (fun m : ℕ => ((R m : ℝ) + 1) / √(m:ℝ)) atTop (𝓝 0) := by
        have h₄ := hR₂.const_mul 2
        rw [mul_zero] at h₄
        refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h₄
        filter_upwards [hR₁.eventually_ge_atTop 1] with m hm
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have h₅ : (1:ℝ) ≤ R m := by exact_mod_cast hm
        have h₆ : (R m : ℝ) ≤ (R m : ℝ) ^ 2 := le_self_pow₀ h₅ two_ne_zero
        change (R m : ℝ) + 1 ≤ 2 * (R m : ℝ) ^ 2
        linarith
      simpa using (h₂.add h₃).const_sub √2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hR₁.eventually_ge_atTop 1,
        hR₂.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with m h₂ h₃ h₄
      refine hlow h₂ h₃ ?_
      have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ m by omega))
      have hss : √(m:ℝ) * √(m:ℝ) = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
      rw [div_lt_iff₀ (by linarith)] at h₄
      have h₅ : (1:ℝ) ≤ R m := by exact_mod_cast h₃
      have h₆ : (R m : ℝ) ≤ (R m : ℝ) ^ 2 := le_self_pow₀ h₅ two_ne_zero
      have h₇ : √(m:ℝ) ≤ m := (le_mul_of_one_le_left (by linarith) hs1).trans hss.le
      have h₈ : (R m : ℝ) + 1 ≤ m := by
        change (R m : ℝ) ^ 2 < _ at h₄
        linarith
      exact_mod_cast h₈
    · filter_upwards [eventually_ge_atTop 2] with m hm using hup hm
  refine leading_value h2p hlim fun ε hε => ?_
  filter_upwards [one_scenario hR₁ hR₂ hε, eventually_gt_atTop 0] with m h hm
  exact h ⟨hm.ne'⟩ (𝒬 m) (z m) (hne m)

end Voting

#print axioms Voting.own_power
