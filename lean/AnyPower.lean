import AnyTotal
import AnyLower
import SPTable
import ShortRangeLimit

/-! # The theorem on an entirely unknown power -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The powers from one to infinity. -/
abbrev Powers : Type := {p : ℝ≥0∞ // 1 ≤ p}

instance (p : Powers) : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨p.2⟩

/-- Utilities of norm one for the power `p`, with a zero last utility if `z` holds. -/
def powerDomain (m : ℕ) (z : Powers → Bool) (p : Powers) : Domain m := (powNorm p m).domain (z p)

/-- The least distortion of a strategyproof rule that knows the power. -/
def knownPower (m : ℕ) (z : Powers → Bool) (p : Powers) : ℝ≥0∞ :=
  optimalIn (fun f => Truthful f (powerDomain m z p)) (powerDomain m z p)

/-- The loss of a rule against the best rule for each power. -/
def powerLoss {m : ℕ} (z : Powers → Bool) (f : Rule m) : ℝ≥0∞ :=
  ⨆ p, distortion f (powerDomain m z p) / knownPower m z p

/-- One minus the reciprocal of the power. -/
def coPower (p : Powers) : ℝ := 1 - powExp p

theorem coPower_bounds (p : Powers) : 0 ≤ coPower p ∧ coPower p ≤ 1 := by
  have := powExp_bounds (p : ℝ≥0∞)
  unfold coPower; constructor <;> linarith

/-- The power with a given value of `coPower`. -/
def ofCo (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) : Powers :=
  ⟨(ENNReal.ofReal (1 - r))⁻¹, by
    rw [ENNReal.one_le_inv]
    exact ENNReal.ofReal_le_one.mpr (by linarith)⟩

theorem coPower_ofCo (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) : coPower (ofCo r h) = r := by
  unfold coPower powExp ofCo
  rw [ENNReal.toReal_inv, inv_inv, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem ofCo_coPower (p : Powers) : ofCo (coPower p) (coPower_bounds p) = p := by
  have h : powExp (ofCo (coPower p) (coPower_bounds p) : ℝ≥0∞) = powExp (p : ℝ≥0∞) := by
    have := coPower_ofCo (coPower p) (coPower_bounds p)
    unfold coPower at this ⊢
    linarith
  exact Subtype.ext (powExp_injective h)

theorem power_prefix (p : Powers) {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (powNorm p m).prefixNorm j = (j:ℝ) ^ (1 - coPower p) := by
  rw [powNorm_prefix _ hj hjm, coPower]; congr 1; ring

theorem prefix_cap {m : ℕ} (N : SymNorm m) {j : ℕ} (h : m ≤ j) : N.prefixNorm j = N.prefixNorm m := by
  have h₁ : (Finset.univ.filter fun i : Fin m => (i:ℕ) < j) =
      Finset.univ.filter fun i : Fin m => (i:ℕ) < m := by
    refine Finset.filter_congr fun i _ => ?_
    have := i.2
    constructor <;> intro <;> omega
  unfold SymNorm.prefixNorm
  rw [h₁]

/-! ## Continuous families of targets -/

/-- Three ranges of powers. -/
abbrev Ranges (lo hi : Fin 3 → ℝ) : Type := {l : Fin 3 × ℝ // l.2 ∈ Set.Icc (lo l.1) (hi l.1)}

theorem attained_ranges {m : ℕ} (hm : 0 < m) {lo hi : Fin 3 → ℝ} (h₀ : ∀ i, 0 ≤ lo i)
    (h : ∀ i, lo i ≤ hi i) {cf : Fin 3 → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (cf i) (Set.Icc (lo i) (hi i))) {a : Ranges lo hi → ℕ → ℝ}
    {κ : ℕ → ℝ} (hκ : ∀ j, 1 ≤ j → 0 < κ j)
    (ha : ∀ l j, 1 ≤ j → a l j = κ j ^ (1 - l.1.2)) :
    Attained m a (fun l => cf l.1.1 l.1.2 * span m l.1.2 / m) := by
  intro B hB j hj
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hk := hκ j hj
  set k := κ j with hkdef
  let φ : Fin 3 → ℝ → ℝ := fun i r => m / (4 * B * k ^ (1 - r)) *
    max 0 (cf i r * span m r / m - B * (j - k ^ (1 - r)) / m) ^ 2
  have hφ : ∀ i, ContinuousOn (φ i) (Set.Icc (lo i) (hi i)) := by
    intro i
    have h₁ : ContinuousOn (fun r : ℝ => k ^ (1 - r)) (Set.Icc (lo i) (hi i)) := by
      refine Continuous.continuousOn ?_
      exact (Real.continuous_const_rpow hk.ne').comp (continuous_const.sub continuous_id)
    have h₂ : ContinuousOn (fun r : ℝ => span m r) (Set.Icc (lo i) (hi i)) := by
      unfold span
      refine (Real.continuous_const_rpow hmr.ne').comp_continuousOn ?_
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun r hr => ?_
      have := (h₀ i).trans hr.1
      positivity
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (h₁.const_smul (4 * B)) ?_) ?_
    · intro r _
      have : 0 < k ^ (1 - r) := Real.rpow_pos_of_pos hk _
      positivity
    · refine ContinuousOn.pow (ContinuousOn.sup continuousOn_const (ContinuousOn.sub ?_ ?_)) 2
      · exact ((hc i).mul h₂).div_const _
      · exact ((continuousOn_const.sub h₁).const_smul B).div_const _
  choose r hr hmax using fun i => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (h i)) (hφ i)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => φ i (r i)
  have hprice : ∀ l : Ranges lo hi,
      price m a (fun l => cf l.1.1 l.1.2 * span m l.1.2 / m) B l j = φ l.1.1 l.1.2 := fun l => by
    unfold price rest₀; rw [ha l j hj]
  refine ⟨⟨(i₀, r i₀), hr i₀⟩, fun l' => ?_⟩
  rw [hprice, hprice]
  exact (hmax l'.1.1 l'.2).trans (hi₀ l'.1.1)

/-! ## Rules that know the power -/

/-- The conclusion of the theorem on equal frontiers for one number of candidates. -/
def SameAt (m : ℕ) (ε : ℝ) : Prop := ∀ (_ : NeZero m) (L : Type)
    (N : L → SymNorm m) (z : L → Bool) (t : L → ℝ), (∀ l, 0 < t l) →
    Attained m (fun l => (N l).prefixNorm) t →
    (∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ cost (fun l => (N l).domain (z l)) t f ≤
      ENNReal.ofReal ((1 + ε) * frontier m (fun l => (N l).prefixNorm) t)) ∧
    ∀ f : Rule m, f.Valid → Restricted f →
      ENNReal.ofReal ((1 - ε) * frontier m (fun l => (N l).prefixNorm) t) ≤
        cost (fun l => (N l).flatDomain) t f

theorem powers_frontier {m : ℕ} {L : Type*} (P : L → Powers) (t : L → ℝ) :
    frontier m (fun l => (powNorm (P l) m).prefixNorm) t =
      frontier m (famNorm fun l => coPower (P l)) t :=
  frontier_congr fun _ _ hj => power_prefix _ (Finset.mem_Icc.mp hj).1
    ((Finset.mem_Icc.mp hj).2.trans (Nat.sqrt_le_self m))

variable {m : ℕ} {z : Powers → Bool} {ε a : ℝ}

theorem known_lower [NeZero m] (hS : SameAt m ε) (hε : ε ≤ 1) (p : Powers) (ha : 0 < a)
    (h : 1 - ε ≤ frontier m (famNorm fun _ : Unit => coPower p)
      (famTarget m (fun _ => coPower p) fun _ => a)) :
    ENNReal.ofReal ((1 - ε) ^ 2 / (a * span m (coPower p) / m)) ≤ knownPower m z p := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : 0 < a * span m (coPower p) / m := by
    have := span_pos hm (coPower p)
    have : (0:ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  obtain ⟨_, h₂⟩ := hS inferInstance Unit (fun _ => powNorm p m) (fun _ => z p)
    (famTarget m (fun _ => coPower p) fun _ => a) (fun _ => ht) attained_of_finite
  rw [powers_frontier fun _ : Unit => p] at h₂
  have hne : ENNReal.ofReal (a * span m (coPower p) / m) ≠ 0 := by simpa using ht
  refine le_iInf₂ fun f hf => ?_
  rw [ENNReal.ofReal_div_of_pos ht,
    ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((h₂ f hf.1
    (Or.inr ⟨_, (powNorm p m).domain_rich (z p), hf.2⟩)).trans ?_)
  · rw [sq]; exact mul_le_mul_of_nonneg_left h (by linarith)
  · exact iSup_le fun _ => mul_le_mul' le_rfl
      (distortion_mono ((powNorm p m).flatDomain_subset (z p)))

theorem known_upper [NeZero m] (hS : SameAt m ε) (hε : 0 ≤ ε) (p : Powers) (ha : 0 < a)
    (h : frontier m (famNorm fun _ : Unit => coPower p)
      (famTarget m (fun _ => coPower p) fun _ => a) ≤ 1) :
    knownPower m z p ≤ ENNReal.ofReal ((1 + ε) / (a * span m (coPower p) / m)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : 0 < a * span m (coPower p) / m := by
    have := span_pos hm (coPower p)
    have : (0:ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  obtain ⟨⟨f, hf, hs, h₂⟩, _⟩ := hS inferInstance Unit (fun _ => powNorm p m) (fun _ => z p)
    (famTarget m (fun _ => coPower p) fun _ => a) (fun _ => ht) attained_of_finite
  rw [powers_frontier fun _ : Unit => p] at h₂
  have hne : ENNReal.ofReal (a * span m (coPower p) / m) ≠ 0 := by simpa using ht
  refine (iInf₂_le f ⟨hf, hs.truthful.mono (Set.subset_univ _)⟩).trans ?_
  rw [ENNReal.ofReal_div_of_pos ht,
    ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine (le_iSup (fun l : Unit => ENNReal.ofReal (famTarget m (fun _ => coPower p) (fun _ => a) l) *
    distortion f ((powNorm p m).domain (z p))) ()).trans (h₂.trans (ENNReal.ofReal_le_ofReal ?_))
  nlinarith

/-! ## Families of powers as families of norms -/

section
variable {lo hi : Fin 3 → ℝ}

/-- The power at a point of the ranges. -/
def pick (h₀ : ∀ i, 0 ≤ lo i) (h₁ : ∀ i, hi i ≤ 1) (l : Ranges lo hi) : Powers :=
  ofCo l.1.2 ⟨(h₀ _).trans l.2.1, l.2.2.trans (h₁ _)⟩

theorem coPower_pick (h₀ : ∀ i, 0 ≤ lo i) (h₁ : ∀ i, hi i ≤ 1) (l : Ranges lo hi) :
    coPower (pick h₀ h₁ l) = l.1.2 := coPower_ofCo _ _

theorem pick_attained (hm : 0 < m) (h₀ : ∀ i, 0 ≤ lo i) (h₁ : ∀ i, hi i ≤ 1)
    (h : ∀ i, lo i ≤ hi i) {cf : Fin 3 → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (cf i) (Set.Icc (lo i) (hi i))) :
    Attained m (fun l => (powNorm (pick h₀ h₁ l) m).prefixNorm)
      (famTarget m (fun l : Ranges lo hi => l.1.2) fun l => cf l.1.1 l.1.2) ∧
    Attained m (famNorm fun l : Ranges lo hi => l.1.2)
      (famTarget m (fun l : Ranges lo hi => l.1.2) fun l => cf l.1.1 l.1.2) := by
  constructor
  · refine attained_ranges hm h₀ h hc (κ := fun j => ((min j m : ℕ) : ℝ))
      (fun j hj => Nat.cast_pos.mpr (by omega)) fun l j hj => ?_
    rcases le_total j m with hjm | hjm
    · rw [power_prefix _ hj hjm, coPower_pick, min_eq_left hjm]
    · rw [prefix_cap _ hjm, power_prefix _ hm le_rfl, coPower_pick, min_eq_right hjm]
  · exact attained_ranges hm h₀ h hc (κ := fun j => (j:ℝ)) (fun j hj => Nat.cast_pos.mpr hj)
      fun l j _ => rfl

theorem pick_frontier (h₀ : ∀ i, 0 ≤ lo i) (h₁ : ∀ i, hi i ≤ 1) (t : Ranges lo hi → ℝ) :
    frontier m (fun l => (powNorm (pick h₀ h₁ l) m).prefixNorm) t =
      frontier m (famNorm fun l : Ranges lo hi => l.1.2) t := by
  rw [powers_frontier]
  exact frontier_congr fun l j _ => by simp only [famNorm, coPower_pick]

end

/-- **One rule for every power.** -/
theorem loss_upper {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Powers → Bool, ∃ f : Rule m, f.Valid ∧ ScoreRule f ∧
      powerLoss z f ≤ ENNReal.ofReal ((1 + ε) ^ 2 / (1 - ε) ^ 2 / gam (Real.log m)) := by
  obtain ⟨q₀, hq₀, hq₀', hmid⟩ := single_middle hε (by linarith)
  obtain ⟨q₁, hq₁, hq₁₀, hq₁'⟩ : ∃ q₁, 0 < q₁ ∧ q₁ ≤ q₀ ∧ q₁ ≤ 1 / 32 :=
    ⟨min q₀ (1 / 32), by positivity, min_le_left _ _, min_le_right _ _⟩
  filter_upwards [same_frontier hε, single_near, single_far hq₁, hmid, family_upper hε hq₁ hq₁',
    eventually_ge_atTop 2, (qmin_tendsto.comp log_large).eventually_le_const hq₁,
    log_large.eventually_gt_atTop 1] with m hS hnear hfar hmid hfam hm hqm hx₁ z
  have hne : NeZero m := ⟨by omega⟩
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_apply] at hqm
  set x := Real.log m with hx
  have hγ := gam_pos hx₁
  have hq := qmin_pos (by linarith : 0 < x)
  let lo : Fin 3 → ℝ := ![0, qmin x, q₁]
  let hi : Fin 3 → ℝ := ![qmin x, q₁, 1]
  let cf : Fin 3 → ℝ → ℝ := ![fun _ => 8 * √(qmin x), fun r => √r, fun _ => 8]
  have h₀ : ∀ i, 0 ≤ lo i := by
    intro i; fin_cases i
    · exact le_rfl
    · exact hq.le
    · exact hq₁.le
  have h₁ : ∀ i, hi i ≤ 1 := by
    intro i; fin_cases i
    · exact hqm.trans (by linarith)
    · exact (by linarith : q₁ ≤ 1)
    · exact le_rfl
  have hle : ∀ i, lo i ≤ hi i := by
    intro i; fin_cases i
    · exact hq.le
    · exact hqm
    · exact (by linarith : q₁ ≤ 1)
  have hcf : ∀ i r, lo i ≤ r → 0 < cf i r := by
    intro i r hr
    have hsq := Real.sqrt_pos.mpr hq
    fin_cases i
    · exact (by positivity : 0 < 8 * √(qmin x))
    · exact Real.sqrt_pos.mpr (hq.trans_le hr)
    · exact (by norm_num : (0:ℝ) < 8)
  have hc : ∀ i, ContinuousOn (fun r => gam x * cf i r) (Set.Icc (lo i) (hi i)) := by
    intro i
    refine continuousOn_const.mul ?_
    fin_cases i
    · exact continuousOn_const
    · exact Real.continuous_sqrt.continuousOn
    · exact continuousOn_const
  have hsingle : ∀ (i : Fin 3) (r : ℝ), lo i ≤ r → r ≤ hi i → 1 - ε ≤
      frontier m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => cf i r) := by
    intro i r hr hr'
    fin_cases i
    · exact (by linarith : 1 - ε ≤ 1).trans (hnear r hr hr')
    · exact (hmid r hr (le_trans hr' hq₁₀)).1
    · exact (by linarith : 1 - ε ≤ 1).trans (hfar r hr hr')
  obtain ⟨hatt, hatt'⟩ := pick_attained (m := m) (by omega) h₀ h₁ hle hc
  have ht : ∀ l : Ranges lo hi, 0 < famTarget m (fun l : Ranges lo hi => l.1.2)
      (fun l => gam x * cf l.1.1 l.1.2) l := fun l => by
    have := span_pos (by omega : 0 < m) l.1.2
    have := hcf l.1.1 l.1.2 l.2.1
    unfold famTarget; positivity
  obtain ⟨⟨f, hf, hs, hcost⟩, _⟩ := hS hne _ (fun l => powNorm (pick h₀ h₁ l) m)
    (fun l => z (pick h₀ h₁ l)) _ ht hatt
  rw [pick_frontier] at hcost
  have hF := hfam _ _ _ (fun l => by
    obtain ⟨⟨i, r⟩, hr⟩ := l
    fin_cases i
    · exact Or.inl ⟨hr.1, hr.2, rfl⟩
    · exact Or.inr (Or.inl ⟨hr.1, hr.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨hr.1, hr.2, rfl⟩)) hatt'
  have hcost' := hcost.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ 1 + ε)))
  rw [cost_le_iff ht hf (by positivity)] at hcost'
  refine ⟨f, hf, hs, iSup_le fun p => ?_⟩
  obtain ⟨i, hi₁, hi₂⟩ : ∃ i, lo i ≤ coPower p ∧ coPower p ≤ hi i := by
    obtain ⟨g₀, g₁⟩ := coPower_bounds p
    rcases le_total (coPower p) (qmin x) with h | h
    · exact ⟨0, g₀, h⟩
    rcases le_total (coPower p) q₁ with h' | h'
    · exact ⟨1, h, h'⟩
    · exact ⟨2, h', g₁⟩
  let l : Ranges lo hi := ⟨(i, coPower p), hi₁, hi₂⟩
  have hl : pick h₀ h₁ l = p := ofCo_coPower p
  have hM := hcost' l
  rw [hl] at hM
  have hpos := hcf i (coPower p) hi₁
  have hlow := known_lower (z := z) hS (by linarith) p hpos (hsingle i _ hi₁ hi₂)
  set s := cf i (coPower p) * span m (coPower p) / m with hsdef
  have hs₀ : 0 < s := by
    have := span_pos (by omega : 0 < m) (coPower p)
    rw [hsdef]; positivity
  have htl : famTarget m (fun l : Ranges lo hi => l.1.2) (fun l => gam x * cf l.1.1 l.1.2) l =
      gam x * s := by
    unfold famTarget; rw [hsdef]; ring
  rw [htl] at hM
  have hD := (distortion_le_iff hf (by positivity)).mpr hM
  refine ENNReal.div_le_of_le_mul (hD.trans (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hlow)))
  have hε₂ : 0 < 1 - ε := by linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **No rule is close for every power.** -/
theorem loss_lower {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ (z : Powers → Bool) (f : Rule m), f.Valid → Restricted f →
      ENNReal.ofReal ((1 - ε) ^ 2 / (1 + ε) / gam (Real.log m)) ≤ powerLoss z f := by
  obtain ⟨q₁, hq₁, hq₁', hmid⟩ := single_middle hε (by linarith)
  obtain ⟨v, u, hv, hvu, hfam⟩ := family_lower hε (by linarith)
  have hsmall : Tendsto (fun x => tlog x * qmin x) atTop (𝓝 0) := by
    have h₁ := tlog_ratio.mul (log_pow_small 1 (by norm_num : (0:ℝ) < 1 / 3))
    rw [mul_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    rw [qmin]; field_simp
  filter_upwards [same_frontier hε, hmid, hfam, eventually_ge_atTop 2,
    log_large.eventually_gt_atTop 1, (tlog_tendsto.comp log_large).eventually_ge_atTop (u / q₁),
    (tlog_tendsto.comp log_large).eventually_gt_atTop 0,
    (hsmall.comp log_large).eventually_le_const hv] with m hS hmid hfam hm hx₁ hut ht₀ hvq z f hf hres
  have hne : NeZero m := ⟨by omega⟩
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_apply] at hut ht₀ hvq
  set x := Real.log m with hx
  set t := tlog x with ht
  have hu : 0 < u := by linarith
  have hγ := gam_pos hx₁
  have hq := qmin_pos (by linarith : 0 < x)
  have hut' : u / t ≤ q₁ := by
    rw [div_le_iff₀ hq₁] at hut
    rw [div_le_iff₀ ht₀]; linarith
  have hvq' : qmin x ≤ v / t := by rw [le_div_iff₀ ht₀]; linarith
  let lo : Fin 3 → ℝ := fun _ => v / t
  let hi : Fin 3 → ℝ := fun _ => u / t
  have h₀ : ∀ i, 0 ≤ lo i := fun _ => by positivity
  have h₁ : ∀ i, hi i ≤ 1 := fun _ => hut'.trans (by linarith)
  have hle : ∀ i, lo i ≤ hi i := fun _ => by
    change v / t ≤ u / t
    gcongr
  obtain ⟨hatt, hatt'⟩ := pick_attained (m := m) (by omega) h₀ h₁ hle
    (cf := fun _ r => gam x * √r) fun _ =>
      continuousOn_const.mul Real.continuous_sqrt.continuousOn
  have hroot : ∀ l : Ranges lo hi, 0 < √l.1.2 := fun l =>
    Real.sqrt_pos.mpr ((by positivity : 0 < v / t).trans_le l.2.1)
  have hs₀ : ∀ l : Ranges lo hi, 0 < √l.1.2 * span m l.1.2 / m := fun l => by
    have := span_pos (by omega : 0 < m) l.1.2
    have := hroot l
    positivity
  have htl : ∀ l : Ranges lo hi, famTarget m (fun l : Ranges lo hi => l.1.2)
      (fun l => gam x * √l.1.2) l = gam x * (√l.1.2 * span m l.1.2 / m) := fun l => by
    unfold famTarget; ring
  have htp : ∀ l : Ranges lo hi, 0 < famTarget m (fun l : Ranges lo hi => l.1.2)
      (fun l => gam x * √l.1.2) l := fun l => by
    rw [htl]; exact mul_pos hγ (hs₀ l)
  obtain ⟨_, hcost⟩ := hS hne _ (fun l => powNorm (pick h₀ h₁ l) m)
    (fun l => z (pick h₀ h₁ l)) _ htp hatt
  rw [pick_frontier] at hcost
  have hF := hfam _ _ _ (fun l => ⟨(h₀ l.1.1).trans l.2.1, l.2.2.trans (h₁ l.1.1)⟩)
    (fun r hr hr' => ⟨⟨(0, r), hr, hr'⟩, rfl, rfl⟩) hatt'
  have hε₂ : 0 < 1 - ε := by linarith
  have hlow : ENNReal.ofReal ((1 - ε) ^ 2) ≤ ENNReal.ofReal (gam x * (1 + ε)) * powerLoss z f := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hcost f hf hres).trans (iSup_le fun l => ?_))
    · rw [sq]; exact mul_le_mul_of_nonneg_left hF hε₂.le
    · have hco := coPower_pick h₀ h₁ l
      have hup : knownPower m z (pick h₀ h₁ l) ≤
          ENNReal.ofReal ((1 + ε) / (√l.1.2 * span m l.1.2 / m)) := by
        have := known_upper (z := z) hS hε.le (pick h₀ h₁ l) (hroot l) (by
          rw [hco]; exact (hmid _ (hvq'.trans l.2.1) (l.2.2.trans hut')).2)
        rwa [hco] at this
      have hpos : knownPower m z (pick h₀ h₁ l) ≠ 0 := by
        have := known_lower (z := z) hS (by linarith) (pick h₀ h₁ l) (hroot l) (by
          rw [hco]; exact (hmid _ (hvq'.trans l.2.1) (l.2.2.trans hut')).1)
        rw [hco] at this
        have h₂ : 0 < (1 - ε) ^ 2 / (√l.1.2 * span m l.1.2 / m) := div_pos (by positivity) (hs₀ l)
        exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr h₂) this).ne'
      have hfin : knownPower m z (pick h₀ h₁ l) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
      have hD : distortion f (powerDomain m z (pick h₀ h₁ l)) ≤
          powerLoss z f * knownPower m z (pick h₀ h₁ l) := by
        rw [← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hfin)]
        exact le_iSup (fun p => distortion f (powerDomain m z p) / knownPower m z p) _
      have hD' := (distortion_mono (f := f)
        ((powNorm (pick h₀ h₁ l) m).flatDomain_subset (z (pick h₀ h₁ l)))).trans hD
      refine (mul_le_mul' le_rfl (hD'.trans (mul_le_mul' le_rfl hup))).trans (le_of_eq ?_)
      rw [htl, mul_left_comm, ← ENNReal.ofReal_mul (mul_pos hγ (hs₀ l)).le, mul_comm]
      congr 2
      rw [mul_assoc, mul_div_cancel₀ _ (hs₀ l).ne']
  have hpos : 0 < gam x * (1 + ε) := by positivity
  have e : (1 - ε) ^ 2 / (1 + ε) / gam x = (1 - ε) ^ 2 / (gam x * (1 + ε)) := by field_simp
  rw [e, ENNReal.ofReal_div_of_pos hpos]
  exact ENNReal.div_le_of_le_mul' hlow

/-- **Unknown power.** In each of the classes of Theorem 14, the least worst loss against the best
strategyproof rule that knows the power is asymptotic to `√(log m) / log (log m)`. The last utility
may be required to be zero for some powers, and the choice may depend on `m`. -/
theorem unknown_power {C : ∀ m, Rule m → Prop} (hC : Between C) (z : ℕ → Powers → Bool) :
    Tendsto (fun m : ℕ => (⨅ (f : Rule m) (_ : f.Valid ∧ C m f), powerLoss (z m) f).toReal /
      (√(Real.log m) / Real.log (Real.log m))) atTop (𝓝 1) := by
  have hs : ∀ x : ℝ, √x / Real.log x = 1 / gam x := fun x => by unfold gam; rw [one_div_div]
  refine ratio_tendsto ?_ (fun ε hε => ?_) (fun ε hε => ?_) zero_le_one
  · filter_upwards [log_large.eventually_gt_atTop 1] with m hm
    rw [hs]; exact one_div_pos.mpr (gam_pos hm)
  · obtain ⟨e, he, heε, he₁⟩ : ∃ e, 0 < e ∧ 8 * e ≤ ε ∧ e ≤ 1 / 8 :=
      ⟨min (ε / 8) (1 / 8), by positivity, by linarith [min_le_left (ε / 8) (1 / 8)],
        min_le_right _ _⟩
    filter_upwards [loss_lower he (by linarith), log_large.eventually_gt_atTop 1] with m h hm
    refine le_iInf₂ fun f hf => le_trans (ENNReal.ofReal_le_ofReal ?_)
      (h (z m) f hf.1 ((hC m f).2 hf.2))
    rw [hs, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (gam_pos hm).le
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨e, he, heε, he₁⟩ : ∃ e, 0 < e ∧ 8 * e ≤ ε ∧ e ≤ 1 / 16 :=
      ⟨min (ε / 8) (1 / 16), by positivity, by linarith [min_le_left (ε / 8) (1 / 16)],
        min_le_right _ _⟩
    filter_upwards [loss_upper he (by linarith), log_large.eventually_gt_atTop 1] with m h hm
    obtain ⟨f, hf, hsc, hle⟩ := h (z m)
    refine (iInf₂_le f ⟨hf, (hC m f).1 hsc⟩).trans (hle.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hs, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (gam_pos hm).le
    have : 0 < 1 - e := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h₁ : (1 + 8 * e) * (1 - e) ^ 2 ≤ (1 + ε) * (1 - e) ^ 2 := by gcongr
    nlinarith [sq_nonneg e, mul_pos he he]

end Voting

#print axioms Voting.unknown_power
