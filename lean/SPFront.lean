import SPCredit

/-! # The strategyproof frontier for unit sum and unit range -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The two familiar normalizations: `true` is unit sum, `false` is unit range. -/
def endNorm (l : Bool) (m : ℕ) : SymNorm m := if l then powNorm 1 m else powNorm ∞ m
def endExp (l : Bool) : ℝ := if l then 1 else 0

theorem endExp_injective : Function.Injective endExp := by
  intro a b; cases a <;> cases b <;> simp [endExp]

theorem endExp_bounds (l : Bool) : 0 ≤ endExp l ∧ endExp l ≤ 1 := by
  cases l <;> simp [endExp]

theorem endNorm_prefix (m : ℕ) (l : Bool) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (endNorm l m).prefixNorm j = (j:ℝ) ^ endExp l := by
  cases l
  · simpa [endNorm, endExp, powExp] using powNorm_prefix ∞ hj hjm
  · simpa [endNorm, endExp, powExp] using powNorm_prefix 1 hj hjm

theorem sum_flat {m : ℕ} [NeZero m] : (endNorm true m).flatDomain ⊆ unitSum m := by
  intro u hu
  have h₀ : ∀ a, 0 ≤ u a := by
    obtain ⟨S, hS, _, rfl⟩ := hu
    intro a
    have := (endNorm true m).prefixNorm_pos (Finset.card_pos.mpr hS)
    dsimp only
    split_ifs <;> positivity
  exact (powNorm_one_domain h₀).mp ((endNorm true m).flatDomain_subset false hu)

theorem range_flat {m : ℕ} : (endNorm false m).flatDomain ⊆ binary m := by
  classical
  rintro u ⟨S, hS, hSm, rfl⟩
  rw [endNorm_prefix m false _ (Finset.card_pos.mpr hS) hSm.le]
  simp only [endExp, Bool.false_eq_true, if_false, Real.rpow_zero, div_one]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · by_cases h : a ∈ S <;> simp [h]
  · obtain ⟨a, ha⟩ := hS
    exact ⟨a, by simp [ha]⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
      by_contra hcon
      have : S = Finset.univ := by ext a; simpa using not_exists_not.mp hcon a
      rw [this, Finset.card_univ, Fintype.card_fin] at hSm
      exact lt_irrefl _ hSm
    exact ⟨a, by simp [ha]⟩

/-- The scale of distortion under each normalization. -/
def endScale (l : Bool) (m : ℕ) : ℝ := if l then √(m * Real.log m) else (m:ℝ) ^ (2 / 3 : ℝ)

theorem endScale_pos (l : Bool) {m : ℕ} (hm : 2 ≤ m) : 0 < endScale l m := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  unfold endScale
  split_ifs <;> positivity

theorem end_target (l : Bool) (c : ℝ) {m : ℕ} (hm : 0 < m) :
    powerTarget (endExp l) c m = c / endScale l m := by
  cases l
  · have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
    simp only [endExp, endScale, powerTarget, powerScale, Bool.false_eq_true, if_false,
      zero_ne_one, sub_zero]
    have h : (m:ℝ) = (m:ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hmr]; norm_num
    have h₁ : (m:ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmr _).ne'
    have h₂ : (m:ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmr _).ne'
    rw [div_eq_div_iff hmr.ne' h₂]
    linear_combination (-c) * h
  · simp [endExp, endScale, powerTarget]

/-- The scale of unit sum is smaller. -/
theorem endScale_ratio :
    Tendsto (fun m : ℕ => endScale true m / endScale false m) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h₂ := (h₁.comp (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  rw [Real.sqrt_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hl : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  simp only [Function.comp_apply, endScale, if_true, Bool.false_eq_true, if_false]
  have h₃ : (m:ℝ) ^ (2 / 3 : ℝ) = √((m:ℝ) ^ (4 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hmr.le]; norm_num
  have h₄ : (m:ℝ) ^ (4 / 3 : ℝ) = m * (m:ℝ) ^ (1 / 3 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (m:ℝ)]
    rw [← Real.rpow_add hmr]; norm_num
  rw [h₃, ← Real.sqrt_div (by positivity), h₄, mul_div_mul_left _ _ hmr.ne']

theorem powerTarget_smul (β θ c : ℝ) (m : ℕ) :
    powerTarget β (θ * c) m = θ * powerTarget β c m := by
  unfold powerTarget
  split_ifs <;> ring

/-- **Necessity.** Restricted rules that guarantee fractions `c l` of the two scales, in the limit
and on utilities constant on a proper prefix, have a split of probability that pays for both. -/
theorem front_necessity {c : Bool → ℝ} (hc : ∀ l, 0 ≤ c l) {f : ∀ m, Rule m}
    (hf : ∀ᶠ m in atTop, (f m).Valid ∧ Restricted (f m))
    (h : ∀ l, 0 < c l → ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop,
      distortion (f m) (endNorm l m).flatDomain ≤ ENNReal.ofReal (endScale l m / (θ * c l))) :
    ∃ B, 0 < B ∧ B + c true ^ 2 / (8 * B) + c false ^ 3 / (12 * B ^ 2) ≤ 1 := by
  classical
  by_cases hne : ∃ l, 0 < c l
  swap
  · push Not at hne
    refine ⟨1, one_pos, ?_⟩
    rw [le_antisymm (hne true) (hc true), le_antisymm (hne false) (hc false)]
    norm_num
  obtain ⟨l₀, hl₀⟩ := hne
  have : Nonempty {l // 0 < c l} := ⟨⟨l₀, hl₀⟩⟩
  have key := powerLimit_closed (L := {l // 0 < c l}) (β := fun l => endExp l) (c := fun l => c l)
    (fun l => (endExp_bounds l).1) (fun l => (endExp_bounds l).2) (fun l => l.2) ?_
  · obtain ⟨B, hB, hle⟩ := key
    refine ⟨B, hB, le_trans (le_of_eq ?_) hle⟩
    have h₁ : ∑ l : {l // 0 < c l}, powerTerm (endExp l) (c l) B =
        ∑ l, powerTerm (endExp l) (c l) B := by
      have h₂ := Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun l => 0 < c l)
        fun l => powerTerm (endExp l) (c l) B
      rw [Finset.subtype_univ] at h₂
      rw [h₂]
      refine Finset.sum_filter_of_ne fun l _ hl => lt_of_le_of_ne (hc l) fun h₀ => hl ?_
      rw [← h₀]
      cases l
      · simp only [powerTerm, endExp, Bool.false_eq_true, if_false, zero_ne_one, sub_zero]
        rw [Real.zero_rpow (by norm_num), zero_div]
      · simp [powerTerm, endExp]
    rw [h₁, Fintype.sum_bool]
    simp only [powerTerm, endExp, Bool.false_eq_true, if_false, if_true, zero_ne_one, sub_zero]
    have h₃ : c false ^ (3:ℝ) = c false ^ 3 := by exact_mod_cast Real.rpow_natCast (c false) 3
    have h₄ : B ^ (2:ℝ) = B ^ 2 := Real.rpow_two B
    rw [h₃, h₄]
    ring
  · intro θ hθ hθ₁
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h₁ := power_norms (L := {l // 0 < c l}) (β := fun l => endExp l) (c := fun l => θ * c l)
      (endExp_injective.comp Subtype.val_injective) (fun l => (endExp_bounds l).1)
      (fun l => (endExp_bounds l).2) (fun l => mul_pos hθ l.2) (fun m l => endNorm l m)
      (fun _ => true) (fun m l j hj hjm => endNorm_prefix m l j hj hjm) hε
    have h₂ : ∀ᶠ m in atTop, ∀ l : {l // 0 < c l}, distortion (f m) (endNorm l m).flatDomain ≤
        ENNReal.ofReal (endScale l m / (θ * c l)) :=
      eventually_all.mpr fun l => h l l.2 θ hθ hθ₁
    obtain ⟨m, ⟨_, hlow⟩, hall, ⟨hv, hR⟩, hm⟩ :=
      (h₁.and (h₂.and (hf.and (eventually_ge_atTop 2)))).exists
    have h₃ := (hlow (f m) hv hR).trans (iSup_le fun l => show _ ≤ (1 : ℝ≥0∞) from ?_)
    · have := ENNReal.ofReal_le_one.mp h₃
      linarith
    · have hs := endScale_pos l hm
      have hcl := mul_pos hθ l.2
      refine (mul_le_mul_right (hall l) _).trans (le_of_eq ?_)
      dsimp only
      rw [end_target l _ (by omega : 0 < m), ← ENNReal.ofReal_mul (by positivity),
        div_mul_div_cancel₀ hs.ne', div_self hcl.ne', ENNReal.ofReal_one]

theorem Pays.congr {m : ℕ} {f : Rule m} {a a' : ℕ → ℝ} {c : ℝ} (h : Pays f a c)
    (haa : ∀ j, 1 ≤ j → j ≤ m → a j = a' j) : Pays f a' c := fun n hn P u hu x v hv =>
  h n hn P u hu x v fun i => by
    rw [haa _ (Nat.succ_pos _) (P i x).isLt]; exact hv i

/-- **Sufficiency.** A split that pays for both fractions gives one sequence of fixed rank scores,
which works for every balanced utility. -/
theorem front_sufficiency {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) {B : ℝ} (hB : 0 < B)
    (h : B + η ^ 2 / (8 * B) + ξ ^ 3 / (12 * B ^ 2) ≤ 1) :
    ∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid ∧ ScoreRule (f m)) ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop,
        (0 < η → distortion (f m) (unitSum m) ≤ ENNReal.ofReal (endScale true m / (θ * η))) ∧
        (0 < ξ → ∀ D : Domain m, (∀ u ∈ D, (∀ a, 0 ≤ u a) → u ∈ balanced m) →
          distortion (f m) D ≤ ENNReal.ofReal (endScale false m / (θ * ξ))) := by
  refine diagonal (A := fun m f => f.Valid ∧ ScoreRule f) (Q := fun θ m f =>
    (0 < η → distortion f (unitSum m) ≤ ENNReal.ofReal (endScale true m / (θ * η))) ∧
    (0 < ξ → ∀ D : Domain m, (∀ u ∈ D, (∀ a, 0 ≤ u a) → u ∈ balanced m) →
      distortion f D ≤ ENNReal.ofReal (endScale false m / (θ * ξ)))) exists_scoreRule ?_ ?_
  · rintro θ θ' m f hθ hθθ ⟨h₁, h₂⟩
    have hs : ∀ l, 0 ≤ endScale l m := fun l => by unfold endScale; split_ifs <;> positivity
    refine ⟨fun hp => (h₁ hp).trans (ENNReal.ofReal_le_ofReal ?_),
      fun hp D hD => (h₂ hp D hD).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · have := hs true; gcongr
    · have := hs false; gcongr
  intro θ hθ hθ₁
  set ε := (1 / θ - 1) / 4 with hε
  have hθinv : 1 < 1 / θ := by rwa [lt_div_iff₀ hθ, one_mul]
  have hε₀ : 0 < ε := by rw [hε]; linarith
  have hgap : 1 + 2 * ε < 1 / θ := by rw [hε]; linarith
  -- both targets are raised a little so that they are positive
  obtain ⟨δ, hδg, hδ⟩ : ∃ δ : ℝ,
      B + (η + δ) ^ 2 / (8 * B) + (ξ + δ) ^ 3 / (12 * B ^ 2) < 1 + ε ∧ 0 < δ := by
    have h₁ : Tendsto (fun δ : ℝ => B + (η + δ) ^ 2 / (8 * B) + (ξ + δ) ^ 3 / (12 * B ^ 2))
        (𝓝[>] 0) (𝓝 (B + (η + 0) ^ 2 / (8 * B) + (ξ + 0) ^ 3 / (12 * B ^ 2))) :=
      ((by fun_prop : Continuous fun δ : ℝ =>
        B + (η + δ) ^ 2 / (8 * B) + (ξ + δ) ^ 3 / (12 * B ^ 2)).tendsto 0).mono_left
          nhdsWithin_le_nhds
    rw [add_zero, add_zero] at h₁
    exact ((h₁.eventually_lt_const (by linarith)).and self_mem_nhdsWithin).exists
  set c : Bool → ℝ := fun l => if l then η + δ else ξ + δ with hc
  have hc₀ : ∀ l, 0 < c l := fun l => by cases l <;> simp only [hc] <;> simp <;> linarith
  have hlim : powerLimit endExp c < 1 + ε := by
    refine (powerLimit_le (fun l => (endExp_bounds l).2) hc₀ hB).trans_lt (lt_of_eq_of_lt ?_ hδg)
    rw [Fintype.sum_bool]
    simp only [powerTerm, endExp, hc, Bool.false_eq_true, if_false, if_true, zero_ne_one, sub_zero]
    have h₃ : (ξ + δ) ^ (3:ℝ) = (ξ + δ) ^ 3 := by exact_mod_cast Real.rpow_natCast (ξ + δ) 3
    rw [h₃, Real.rpow_two B]
    ring
  have hN := power_norms endExp_injective (fun l => (endExp_bounds l).1)
    (fun l => (endExp_bounds l).2) hc₀ (fun m l => endNorm l m) (fun l => !l)
    (fun m l j hj hjm => endNorm_prefix m l j hj hjm) hε₀
  have hratio : ∀ᶠ m in atTop, 0 < ξ → endScale true m / endScale false m <
      (1 / θ - (1 + 2 * ε)) / ξ * ((η + δ) / (1 + 2 * ε)) := by
    by_cases hp : 0 < ξ
    · filter_upwards [endScale_ratio.eventually_lt_const (show (0:ℝ) <
        (1 / θ - (1 + 2 * ε)) / ξ * ((η + δ) / (1 + 2 * ε)) by
          have : 0 < 1 / θ - (1 + 2 * ε) := by linarith
          positivity)] with m hm _
      exact hm
    · exact Eventually.of_forall fun _ h => absurd h hp
  filter_upwards [hN, hratio, eventually_ge_atTop 2] with m h₁ h₂ hm
  have hne : NeZero m := ⟨by omega⟩
  obtain ⟨⟨f, hv, hf, hp, _⟩, _⟩ := h₁
  have hs := fun l => endScale_pos l hm
  -- the guarantee for each normalization, on its own scale
  have hpay : ∀ l, Pays f (fun j => (endNorm l m).prefixNorm j)
      ((1 + 2 * ε) * endScale l m / c l) := fun l => by
    refine (hp l).mono hv ?_
    rw [end_target l _ (by omega), div_div_eq_mul_div]
    have hle : powerLimit endExp c + ε ≤ 1 + 2 * ε := by linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hs l).le) (hc₀ l).le
  refine ⟨f, ⟨hv, hf⟩, fun hpos => ?_, fun hpos D hD => ?_⟩
  · refine (distortion_le_iff hv (by have := hs true; positivity)).mpr ?_
    have hR : Ranked (unitSum m) (fun j => (endNorm true m).prefixNorm j) := by
      have h₃ := (endNorm true m).domain_ranked false
      exact ⟨fun p u hu hcons => h₃.cap p u ((powNorm_one_domain hcons.1).mpr hu) hcons,
        fun p u hu hcons => h₃.total p u ((powNorm_one_domain hcons.1).mpr hu) hcons⟩
    refine ((hpay true).meets hR).mono hv ?_
    have h₃ : (1 + 2 * ε) * endScale true m / c true ≤ 1 / θ * endScale true m / η := by
      have := hs true
      have h₄ : η ≤ c true := by simp only [hc, if_true]; linarith
      gcongr
    refine h₃.trans (le_of_eq ?_)
    field_simp
  · refine (distortion_le_iff hv (by have := hs false; positivity)).mpr ?_
    have h₃ : Pays f (fun j => (j:ℝ)) ((1 + 2 * ε) * endScale true m / c true) :=
      (hpay true).congr fun j hj hjm => by
        rw [endNorm_prefix m true j hj hjm]; simp [endExp]
    have h₄ : Pays f (fun _ => 1) ((1 + 2 * ε) * endScale false m / c false) :=
      (hpay false).congr fun j hj hjm => by
        rw [endNorm_prefix m false j hj hjm]; simp [endExp]
    refine (balanced_meets h₃ h₄ hD).mono hv ?_
    have hs₀ := hs false
    have h₅ := h₂ hpos
    rw [div_lt_iff₀ hs₀] at h₅
    have hη' : 0 < η + δ := by linarith
    have hg' : 0 < 1 + 2 * ε := by linarith
    have h₆ : (1 + 2 * ε) * endScale true m / c true ≤
        (1 / θ - (1 + 2 * ε)) / ξ * endScale false m := by
      simp only [hc, if_true]
      rw [div_le_iff₀ hη']
      calc (1 + 2 * ε) * endScale true m ≤ (1 + 2 * ε) * ((1 / θ - (1 + 2 * ε)) / ξ *
            ((η + δ) / (1 + 2 * ε)) * endScale false m) := by gcongr
        _ = _ := by field_simp
    have h₇ : (1 + 2 * ε) * endScale false m / c false ≤ (1 + 2 * ε) * endScale false m / ξ := by
      have h₈ : ξ ≤ c false := by simp only [hc, Bool.false_eq_true, if_false]; linarith
      gcongr
    refine (add_le_add h₆ h₇).trans (le_of_eq ?_)
    field_simp
    ring

end Voting

#print axioms Voting.front_necessity
#print axioms Voting.front_sufficiency
