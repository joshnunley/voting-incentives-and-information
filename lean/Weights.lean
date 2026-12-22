import RecipConst
import FullPortfolio

/-! # The limiting list of the unit-sum rule, and its constants to ten digits

The list that maximizes the limiting objective has the entries `∫ e^(-t) (t / (1 + t))^(j+1) dt`.
They are positive, strictly decreasing and sum to one, and their objective is `C`. Hence every list
that stops at a fixed rank has a strictly smaller value. The recursion of Lemma 5, evaluated with
rational bounds from rank fifty-five backwards, gives the digits of `C`, `κ` and the first two
entries. -/

noncomputable section
open Filter Topology
namespace Voting

theorem fine_upper (k : ℕ) : back recip k 1 ≤ 161562485913121/1000000000000000 ∧ back recip k 2 ≤ 113152770912369/1000000000000000 := by
  have h55 : ∀ k, back recip k 55 ≤ 1/112 := fun k => (recip_half k 55).trans (by norm_num)
  have h54 := recip_up (s := 54) (w := 1116427432217/125000000000000) h55 (by norm_num) (by norm_num)
  have h53 := recip_up (s := 53) (w := 4471315122887/500000000000000) h54 (by norm_num) (by norm_num)
  have h52 := recip_up (s := 52) (w := 1120869082921/125000000000000) h53 (by norm_num) (by norm_num)
  have h51 := recip_up (s := 51) (w := 140748723767/15625000000000) h52 (by norm_num) (by norm_num)
  have h50 := recip_up (s := 50) (w := 9067694327153/1000000000000000) h51 (by norm_num) (by norm_num)
  have h49 := recip_up (s := 49) (w := 1829440247877/200000000000000) h50 (by norm_num) (by norm_num)
  have h48 := recip_up (s := 48) (w := 4623196567317/500000000000000) h49 (by norm_num) (by norm_num)
  have h47 := recip_up (s := 47) (w := 9364590011143/1000000000000000) h48 (by norm_num) (by norm_num)
  have h46 := recip_up (s := 46) (w := 1187597875541/125000000000000) h47 (by norm_num) (by norm_num)
  have h45 := recip_up (s := 45) (w := 4826936344409/500000000000000) h46 (by norm_num) (by norm_num)
  have h44 := recip_up (s := 44) (w := 9822832329363/1000000000000000) h45 (by norm_num) (by norm_num)
  have h43 := recip_up (s := 43) (w := 2501701496213/250000000000000) h44 (by norm_num) (by norm_num)
  have h42 := recip_up (s := 42) (w := 10205158075223/1000000000000000) h43 (by norm_num) (by norm_num)
  have h41 := recip_up (s := 41) (w := 10417490883221/1000000000000000) h42 (by norm_num) (by norm_num)
  have h40 := recip_up (s := 40) (w := 5321821662509/500000000000000) h41 (by norm_num) (by norm_num)
  have h39 := recip_up (s := 39) (w := 2176736111221/200000000000000) h40 (by norm_num) (by norm_num)
  have h38 := recip_up (s := 38) (w := 5568940349199/500000000000000) h39 (by norm_num) (by norm_num)
  have h37 := recip_up (s := 37) (w := 11406722524761/1000000000000000) h38 (by norm_num) (by norm_num)
  have h36 := recip_up (s := 36) (w := 5845438142817/500000000000000) h37 (by norm_num) (by norm_num)
  have h35 := recip_up (s := 35) (w := 11991198843489/1000000000000000) h36 (by norm_num) (by norm_num)
  have h34 := recip_up (s := 34) (w := 123087337149/10000000000000) h35 (by norm_num) (by norm_num)
  have h33 := recip_up (s := 33) (w := 3161179090019/250000000000000) h34 (by norm_num) (by norm_num)
  have h32 := recip_up (s := 32) (w := 13000585000823/1000000000000000) h33 (by norm_num) (by norm_num)
  have h31 := recip_up (s := 31) (w := 1337799732271/100000000000000) h32 (by norm_num) (by norm_num)
  have h30 := recip_up (s := 30) (w := 551154143503/40000000000000) h31 (by norm_num) (by norm_num)
  have h29 := recip_up (s := 29) (w := 14205326932211/1000000000000000) h30 (by norm_num) (by norm_num)
  have h28 := recip_up (s := 28) (w := 458121936203/31250000000000) h29 (by norm_num) (by norm_num)
  have h27 := recip_up (s := 27) (w := 7572711572067/500000000000000) h28 (by norm_num) (by norm_num)
  have h26 := recip_up (s := 26) (w := 7832577575103/500000000000000) h27 (by norm_num) (by norm_num)
  have h25 := recip_up (s := 25) (w := 16222857817243/1000000000000000) h26 (by norm_num) (by norm_num)
  have h24 := recip_up (s := 24) (w := 16822879592741/1000000000000000) h25 (by norm_num) (by norm_num)
  have h23 := recip_up (s := 23) (w := 17470274418561/1000000000000000) h24 (by norm_num) (by norm_num)
  have h22 := recip_up (s := 22) (w := 2271368608979/125000000000000) h23 (by norm_num) (by norm_num)
  have h21 := recip_up (s := 21) (w := 2366481101813/125000000000000) h22 (by norm_num) (by norm_num)
  have h20 := recip_up (s := 20) (w := 2470149786577/125000000000000) h21 (by norm_num) (by norm_num)
  have h19 := recip_up (s := 19) (w := 20668808441817/1000000000000000) h20 (by norm_num) (by norm_num)
  have h18 := recip_up (s := 18) (w := 21158673333/976562500000) h19 (by norm_num) (by norm_num)
  have h17 := recip_up (s := 17) (w := 711517059347/31250000000000) h18 (by norm_num) (by norm_num)
  have h16 := recip_up (s := 16) (w := 23992575195893/1000000000000000) h17 (by norm_num) (by norm_num)
  have h15 := recip_up (s := 15) (w := 25360368941001/1000000000000000) h16 (by norm_num) (by norm_num)
  have h14 := recip_up (s := 14) (w := 13449657464953/500000000000000) h15 (by norm_num) (by norm_num)
  have h13 := recip_up (s := 13) (w := 14322159231649/500000000000000) h14 (by norm_num) (by norm_num)
  have h12 := recip_up (s := 12) (w := 30640596154949/1000000000000000) h13 (by norm_num) (by norm_num)
  have h11 := recip_up (s := 11) (w := 6589565105467/200000000000000) h12 (by norm_num) (by norm_num)
  have h10 := recip_up (s := 10) (w := 1782324530763/50000000000000) h11 (by norm_num) (by norm_num)
  have h9 := recip_up (s := 9) (w := 19423960122001/500000000000000) h10 (by norm_num) (by norm_num)
  have h8 := recip_up (s := 8) (w := 42710814676899/1000000000000000) h9 (by norm_num) (by norm_num)
  have h7 := recip_up (s := 7) (w := 47469785788527/1000000000000000) h8 (by norm_num) (by norm_num)
  have h6 := recip_up (s := 6) (w := 10697520034351/200000000000000) h7 (by norm_num) (by norm_num)
  have h5 := recip_up (s := 5) (w := 61358029002269/1000000000000000) h6 (by norm_num) (by norm_num)
  have h4 := recip_up (s := 4) (w := 72128230203563/1000000000000000) h5 (by norm_num) (by norm_num)
  have h3 := recip_up (s := 3) (w := 87844181332889/1000000000000000) h4 (by norm_num) (by norm_num)
  have h2 := recip_up (s := 2) (w := 113152770912369/1000000000000000) h3 (by norm_num) (by norm_num)
  have h1 := recip_up (s := 1) (w := 161562485913121/1000000000000000) h2 (by norm_num) (by norm_num)
  exact ⟨h1 k, h2 k⟩

theorem fine_lower : 20195310738501/125000000000000 ≤ back recip 54 1 ∧ 11315277090013/100000000000000 ≤ back recip 53 2 := by
  have l55 : (0:ℝ) ≤ back recip 0 55 := le_rfl
  have l54 := recip_down (k := 0) (s := 54) (w := 2272727272727/500000000000000) l55 (by norm_num) (by norm_num)
  have l53 := recip_down (k := 1) (s := 53) (w := 3067826863007/500000000000000) l54 (by norm_num) (by norm_num)
  have l52 := recip_down (k := 2) (s := 52) (w := 436880257769/62500000000000) l53 (by norm_num) (by norm_num)
  have l51 := recip_down (k := 3) (s := 51) (w := 1888285265441/250000000000000) l52 (by norm_num) (by norm_num)
  have l50 := recip_down (k := 4) (s := 50) (w := 7973393081129/1000000000000000) l51 (by norm_num) (by norm_num)
  have l49 := recip_down (k := 5) (s := 49) (w := 8314897183767/1000000000000000) l50 (by norm_num) (by norm_num)
  have l48 := recip_down (k := 6) (s := 48) (w := 2152505395643/250000000000000) l49 (by norm_num) (by norm_num)
  have l47 := recip_down (k := 7) (s := 47) (w := 8877049580093/1000000000000000) l48 (by norm_num) (by norm_num)
  have l46 := recip_down (k := 8) (s := 46) (w := 912721966743/100000000000000) l47 (by norm_num) (by norm_num)
  have l45 := recip_down (k := 9) (s := 45) (w := 1873585219473/200000000000000) l46 (by norm_num) (by norm_num)
  have l44 := recip_down (k := 10) (s := 44) (w := 9604321304277/1000000000000000) l45 (by norm_num) (by norm_num)
  have l43 := recip_down (k := 11) (s := 43) (w := 9840182078147/1000000000000000) l44 (by norm_num) (by norm_num)
  have l42 := recip_down (k := 12) (s := 42) (w := 10078408674013/1000000000000000) l43 (by norm_num) (by norm_num)
  have l41 := recip_down (k := 13) (s := 41) (w := 10321328938721/1000000000000000) l42 (by norm_num) (by norm_num)
  have l40 := recip_down (k := 14) (s := 40) (w := 2114178666779/200000000000000) l41 (by norm_num) (by norm_num)
  have l39 := recip_down (k := 15) (s := 39) (w := 10828806218963/1000000000000000) l40 (by norm_num) (by norm_num)
  have l38 := recip_down (k := 16) (s := 38) (w := 11096618561841/1000000000000000) l39 (by norm_num) (by norm_num)
  have l37 := recip_down (k := 17) (s := 37) (w := 455031867133/40000000000000) l38 (by norm_num) (by norm_num)
  have l36 := recip_down (k := 18) (s := 36) (w := 11667775849651/1000000000000000) l37 (by norm_num) (by norm_num)
  have l35 := recip_down (k := 19) (s := 35) (w := 5987002218513/500000000000000) l36 (by norm_num) (by norm_num)
  have l34 := recip_down (k := 20) (s := 34) (w := 3073995564017/250000000000000) l35 (by norm_num) (by norm_num)
  have l33 := recip_down (k := 21) (s := 33) (w := 12635295897961/1000000000000000) l34 (by norm_num) (by norm_num)
  have l32 := recip_down (k := 22) (s := 32) (w := 1624206633709/125000000000000) l33 (by norm_num) (by norm_num)
  have l31 := recip_down (k := 23) (s := 31) (w := 6686458849947/500000000000000) l32 (by norm_num) (by norm_num)
  have l30 := recip_down (k := 24) (s := 30) (w := 13775147427397/1000000000000000) l31 (by norm_num) (by norm_num)
  have l29 := recip_down (k := 25) (s := 29) (w := 2840527021409/200000000000000) l30 (by norm_num) (by norm_num)
  have l28 := recip_down (k := 26) (s := 28) (w := 14657956117633/1000000000000000) l29 (by norm_num) (by norm_num)
  have l27 := recip_down (k := 27) (s := 27) (w := 7572011768639/500000000000000) l28 (by norm_num) (by norm_num)
  have l26 := recip_down (k := 28) (s := 26) (w := 15664153686493/1000000000000000) l27 (by norm_num) (by norm_num)
  have l25 := recip_down (k := 29) (s := 25) (w := 16222145165173/1000000000000000) l26 (by norm_num) (by norm_num)
  have l24 := recip_down (k := 30) (s := 24) (w := 16822375389983/1000000000000000) l25 (by norm_num) (by norm_num)
  have l23 := recip_down (k := 31) (s := 23) (w := 17469919867873/1000000000000000) l24 (by norm_num) (by norm_num)
  have l22 := recip_down (k := 32) (s := 22) (w := 726828046479/40000000000000) l23 (by norm_num) (by norm_num)
  have l21 := recip_down (k := 33) (s := 21) (w := 9465838466181/500000000000000) l22 (by norm_num) (by norm_num)
  have l20 := recip_down (k := 34) (s := 20) (w := 19761079892183/1000000000000000) l21 (by norm_num) (by norm_num)
  have l19 := recip_down (k := 35) (s := 19) (w := 20668727513137/1000000000000000) l20 (by norm_num) (by norm_num)
  have l18 := recip_down (k := 36) (s := 18) (w := 10833213317157/500000000000000) l19 (by norm_num) (by norm_num)
  have l17 := recip_down (k := 37) (s := 17) (w := 22768509042083/1000000000000000) l18 (by norm_num) (by norm_num)
  have l16 := recip_down (k := 38) (s := 16) (w := 23992550669631/1000000000000000) l17 (by norm_num) (by norm_num)
  have l15 := recip_down (k := 39) (s := 15) (w := 2536035278841/100000000000000) l16 (by norm_num) (by norm_num)
  have l14 := recip_down (k := 40) (s := 14) (w := 13449652205543/500000000000000) l15 (by norm_num) (by norm_num)
  have l13 := recip_down (k := 41) (s := 13) (w := 28644311696861/1000000000000000) l14 (by norm_num) (by norm_num)
  have l12 := recip_down (k := 42) (s := 12) (w := 15320295930281/500000000000000) l13 (by norm_num) (by norm_num)
  have l11 := recip_down (k := 43) (s := 11) (w := 32947822842131/1000000000000000) l12 (by norm_num) (by norm_num)
  have l10 := recip_down (k := 44) (s := 10) (w := 8911622240961/250000000000000) l11 (by norm_num) (by norm_num)
  have l9 := recip_down (k := 45) (s := 9) (w := 388479192471/10000000000000) l10 (by norm_num) (by norm_num)
  have l8 := recip_down (k := 46) (s := 8) (w := 10677703521921/250000000000000) l9 (by norm_num) (by norm_num)
  have l7 := recip_down (k := 47) (s := 7) (w := 47469785448629/1000000000000000) l8 (by norm_num) (by norm_num)
  have l6 := recip_down (k := 48) (s := 6) (w := 1337189999529/25000000000000) l7 (by norm_num) (by norm_num)
  have l5 := recip_down (k := 49) (s := 5) (w := 3067901444947/50000000000000) l6 (by norm_num) (by norm_num)
  have l4 := recip_down (k := 50) (s := 4) (w := 14425646029961/200000000000000) l5 (by norm_num) (by norm_num)
  have l3 := recip_down (k := 51) (s := 3) (w := 87844181306339/1000000000000000) l4 (by norm_num) (by norm_num)
  have l2 := recip_down (k := 52) (s := 2) (w := 11315277090013/100000000000000) l3 (by norm_num) (by norm_num)
  have l1 := recip_down (k := 53) (s := 1) (w := 20195310738501/125000000000000) l2 (by norm_num) (by norm_num)
  exact ⟨l1, l2⟩

theorem second_fine : 20195310738501/125000000000000 ≤ secondConst ∧ secondConst ≤ 161562485913121/1000000000000000 :=
  ⟨fine_lower.1.trans (second_le _), le_of_tendsto' second_tendsto fun k => (fine_upper k).1⟩

theorem expConst_fine : 0.29817368115 < expConst ∧ expConst < 0.29817368117 := by
  obtain ⟨h₁, h₂⟩ := second_fine
  have hC := expConst_pos
  have e : expConst * (4 * (1 - secondConst)) = 1 := by unfold secondConst; field_simp; ring
  constructor <;> nlinarith

/-- **The constant `C = 0.2981736811…` of Section 4.** -/
theorem expConst_digits : 0.2981736811 < expConst ∧ expConst < 0.2981736812 := by
  obtain ⟨h₁, h₂⟩ := expConst_fine
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

/-- **The constant `κ = 1.0921056380…` of Theorem 1.** -/
theorem kappa_digits : 1.0921056380 < kappa ∧ kappa < 1.0921056381 := by
  obtain ⟨h₁, h₂⟩ := expConst_fine
  unfold kappa
  constructor
  · have : (0.5460528190:ℝ) < √expConst := Real.lt_sqrt_of_sq_lt (by norm_num at h₁ ⊢; linarith)
    linarith
  · have : √expConst < 0.54605281905 := (Real.sqrt_lt' (by norm_num)).mpr (by
      norm_num at h₂ ⊢; linarith)
    linarith

/-- The entry at rank `j + 1` of the limiting list. -/
def limitWeight (j : ℕ) : ℝ := moment (j + 1)

theorem limitWeight_cum (j : ℕ) : 1 - cum limitWeight j = (j + 1) * drop j := by
  rw [← rest_succ]; rfl

/-- The entries are positive and strictly decreasing. -/
theorem limitWeight_strict : (∀ j, 0 < limitWeight j) ∧ StrictAnti limitWeight :=
  ⟨fun _ => moment_pos _, strictAnti_nat_of_succ_lt fun j => sub_pos.mp (drop_pos (j + 1))⟩

theorem drop_tendsto : Tendsto drop atTop (𝓝 0) := by
  refine squeeze_zero (fun s => (drop_pos s).le) (fun s => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h₁ : rest (s + 1) ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun i _ => moment_nonneg _)
  rw [rest_succ] at h₁
  rw [le_div_iff₀ (by positivity)]; linarith

theorem rest_antitone : Antitone rest := antitone_nat_of_succ_le fun r => by
  have h₂ : limitWeight r = rest r - rest (r + 1) := by
    simp [limitWeight, rest, Finset.sum_range_succ]
  linarith [limitWeight_strict.1 r]

/-- What remains after `r` entries tends to zero, because the harmonic series diverges. -/
theorem rest_tendsto : Tendsto rest atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun r => ha.trans (rest_pos r),
    fun ε hε => ?_⟩
  suffices h : ∃ r, rest r < ε by
    obtain ⟨r, hr⟩ := h
    filter_upwards [eventually_ge_atTop r] with n hn
    exact (rest_antitone hn).trans_lt hr
  by_contra! h
  have h₁ : ∀ n : ℕ, ε * ∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 1) ≤ 1 := fun n => by
    have h₂ : ∑ i ∈ Finset.range n, drop i = moment 0 - moment n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, drop]; ring
    rw [moment_zero] at h₂
    refine le_trans ?_ (h₂.le.trans (sub_le_self _ (moment_nonneg n)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₃ := h (i + 1)
    rw [rest_succ] at h₃
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (1 / ε)).exists
  rw [div_lt_iff₀ hε] at hn
  linarith [h₁ n]

/-- The objective of the first `r` entries. -/
theorem limitWeight_score (r : ℕ) :
    score (capReward recip 1) r limitWeight = expConst - rest r * drop r / 2 := by
  have h₀ : rest 0 * drop 0 / 2 = expConst := by
    rw [← stationary_zero, stationary]; simp [rest]
  induction r with
  | zero => rw [h₀]; simp [score]
  | succ r ih =>
    have hr : (0:ℝ) < r + 1 := by positivity
    have h₁ : capReward recip 1 r (cum limitWeight r) = drop r := by
      rw [capReward, limitWeight_cum, max_eq_left (mul_nonneg hr.le (drop_pos r).le), recip]
      field_simp
    have h₂ : limitWeight r = rest r - rest (r + 1) := by
      simp [limitWeight, rest, Finset.sum_range_succ]
    rw [score, Finset.sum_range_succ, h₁, h₂]
    change score (capReward recip 1) r limitWeight + _ = _
    have h₃ := rest_eq r
    rw [ih, rest_succ, h₃]
    ring

/-- **The limiting list.** Its entries sum to one and it attains the constant `C`. -/
theorem limitWeight_attains : HasSum limitWeight 1 ∧
    Tendsto (fun r => score (capReward recip 1) r limitWeight) atTop (𝓝 expConst) := by
  have h₂ : Tendsto (fun r => rest r * drop r / 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun r => by have := rest_pos r; have := drop_pos r; positivity)
      (fun r => ?_) drop_tendsto
    have h₁ : rest r ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun i _ => moment_nonneg _)
    have := mul_le_mul_of_nonneg_right h₁ (drop_pos r).le
    linarith [drop_pos r]
  constructor
  · rw [hasSum_iff_tendsto_nat_of_nonneg fun j => (limitWeight_strict.1 j).le]
    have h₃ := tendsto_const_nhds (x := (1:ℝ)) |>.sub rest_tendsto
    rw [sub_zero] at h₃
    refine h₃.congr fun r => ?_
    simp [rest, limitWeight]
  · simp only [limitWeight_score]
    simpa using tendsto_const_nhds.sub h₂

/-- The value strictly increases with the number of ranks used. -/
theorem back_strict {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (ha : Antitone g) :
    ∀ k s, back g k s < back g (k + 1) s
  | 0, s => back_pos hg ha 0 s
  | k + 1, s => by
    have h₁ := back_strict hg ha k (s + 1)
    have h₂ := (back_bounds hg ha (k + 1) (s + 1)).2
    have h₃ : g (s + 1) ≤ g s := ha (Nat.le_succ s)
    have h₄ := hg s
    have h₅ : 0 < g s - back g (k + 1) (s + 1) := by linarith
    change g s ^ 2 / (4 * (g s - back g k (s + 1))) <
      g s ^ 2 / (4 * (g s - back g (k + 1) (s + 1)))
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-- **Every fixed truncation has a strictly smaller value.** -/
theorem truncation_strict {r : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) :
    score (capReward recip 1) r x < expConst := by
  have h₁ := capValue_bound recip_pos recip_antitone r zero_le_one x hx
  rw [one_pow, one_mul] at h₁
  exact h₁.trans_lt ((back_strict recip_pos recip_antitone r 0).trans_le (capValue_recip (r + 1)).1)

/-- **The first two entries are `.40365…` and `.21095…`.** -/
theorem limitWeight_digits : (0.40365 < limitWeight 0 ∧ limitWeight 0 < 0.40366) ∧
    0.21095 < limitWeight 1 ∧ limitWeight 1 < 0.21096 := by
  obtain ⟨h₁, h₂⟩ := expConst_digits
  have h₃ := moment_diff_zero
  have h₄ := moment_parts 0
  rw [moment_zero] at h₃ h₄
  norm_num at h₄
  simp only [limitWeight]
  norm_num
  norm_num at h₁ h₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Voting
#print axioms Voting.kappa_digits
#print axioms Voting.limitWeight_attains
#print axioms Voting.truncation_strict
#print axioms Voting.limitWeight_digits
