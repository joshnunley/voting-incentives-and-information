import AnySingle
import PowerMin

/-! # The target of a single known power, uniformly in the power

The proof of the theorem on an unknown power uses two estimates for one known power. The target is
at most of order `√(q + 1 / log m)` for all powers, and it is asymptotic to the constant of the
corollary on power norms uniformly for `q ≥ (log m) ^ (-1/3)`. -/

noncomputable section
open Filter Topology
namespace Voting

/-! ### Sums of powers with a moving exponent -/

theorem powerSum_moving {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : Tendsto p atTop (𝓝 p₀))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => powerSum (p k - 1) (n k) / (n k : ℝ) ^ p k) atTop (𝓝 (1 / p₀)) := by
  have hnr : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h₁ : Tendsto (fun k => ((n k + 1 : ℕ) : ℝ) / n k) atTop (𝓝 1) := by
    have := (succ_ratio 1).comp hn
    simpa only [Function.comp_def, Real.rpow_one] using this
  have h₂ : Tendsto (fun k => (((n k + 1 : ℕ) : ℝ) / n k) ^ p k) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using h₁.rpow hp (Or.inl one_ne_zero)
  have h₃ : Tendsto (fun k => 1 / (n k : ℝ) ^ p k) atTop (𝓝 0) := by
    have h₄ : Tendsto (fun k => 1 / (n k : ℝ) ^ (p₀ / 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (half_pos hp₀)).comp hnr).const_div_atTop 1
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h₄
    filter_upwards [hp.eventually_const_le (half_lt_self hp₀), hn.eventually_ge_atTop 1]
      with k h₅ h₆
    have h₇ : (1:ℝ) ≤ n k := by exact_mod_cast h₆
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le h₇ h₅)
  have h₇ : Tendsto (fun k => (((n k + 1 : ℕ) : ℝ) / n k) ^ p k - 1 / (n k : ℝ) ^ p k) atTop
      (𝓝 1) := by simpa only [sub_zero] using h₂.sub h₃
  have key : Tendsto (fun k => p k * (powerSum (p k - 1) (n k) / (n k : ℝ) ^ p k)) atTop (𝓝 1) := by
    have lo := h₇.min (tendsto_const_nhds (x := (1:ℝ)))
    have hi := h₇.max (tendsto_const_nhds (x := (1:ℝ)))
    rw [min_self] at lo
    rw [max_self] at hi
    have e : ∀ k, (((n k + 1 : ℕ) : ℝ) / n k) ^ p k - 1 / (n k : ℝ) ^ p k =
        (((n k + 1 : ℕ) : ℝ) ^ p k - 1) / (n k : ℝ) ^ p k := fun k => by
      rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), sub_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [hp.eventually_const_lt hp₀, hn.eventually_ge_atTop 1] with k h₅ h₆
      have hx : 0 < (n k : ℝ) ^ p k := Real.rpow_pos_of_pos (by exact_mod_cast h₆) _
      rw [e, mul_div_assoc']
      rcases le_total 1 (p k) with h | h
      · refine (min_le_right _ _).trans ?_
        rw [le_div_iff₀ hx, one_mul]; exact (powerSum_convex h _).1
      · exact (min_le_left _ _).trans
          (div_le_div_of_nonneg_right (powerSum_concave h₅ h _).1 hx.le)
    · filter_upwards [hp.eventually_const_lt hp₀, hn.eventually_ge_atTop 1] with k h₅ h₆
      have hx : 0 < (n k : ℝ) ^ p k := Real.rpow_pos_of_pos (by exact_mod_cast h₆) _
      rw [e, mul_div_assoc']
      rcases le_total 1 (p k) with h | h
      · exact (div_le_div_of_nonneg_right (powerSum_convex h _).2 hx.le).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [div_le_iff₀ hx, one_mul]; exact (powerSum_concave h₅ h _).2
  refine (key.div hp hp₀.ne').congr' ?_
  filter_upwards [hp.eventually_const_lt hp₀] with k h₅
  change p k * _ / p k = _
  rw [mul_div_cancel_left₀ _ h₅.ne']

theorem cutLimit_expand {β c₀ b : ℝ} (hβ : β < 1) (hc₀ : 0 < c₀) (hb : 0 < b) :
    c₀ ^ 2 * ((c₀ / b) ^ (1 - β) * (1 / (1 - β))) -
      2 * c₀ * b * ((c₀ / b) ^ (2 - β) * (1 / (2 - β))) +
        b ^ 2 * ((c₀ / b) ^ (3 - β) * (1 / (3 - β))) = cutLimit β c₀ b := by
  have hrpos : 0 < c₀ / b := div_pos hc₀ hb
  set r := c₀ / b with hrdef
  have e : c₀ = r * b := by rw [hrdef]; field_simp
  have e₂ : r ^ (2 - β) = r ^ (1 - β) * r := by
    rw [← Real.rpow_add_one hrpos.ne']; congr 1; ring
  have e₃ : r ^ (3 - β) = r ^ (1 - β) * r ^ 2 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpos]; congr 1; push_cast; ring
  have h₁ : 1 - β ≠ 0 := by linarith
  have h₂ : 2 - β ≠ 0 := by linarith
  have h₃ : 3 - β ≠ 0 := by linarith
  rw [cutLimit, ← hrdef, e₂, e₃, e]
  field_simp
  ring

/-- The limit of a truncated sum when the exponent also moves. -/
theorem cutSum_moving {β : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : β₀ < 1) (hβ : Tendsto β atTop (𝓝 β₀))
    {h c : ℕ → ℝ} {J : ℕ → ℕ} {c₀ b : ℝ} (hh : Tendsto h atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hc₀ : 0 < c₀) (hb : 0 < b)
    (hJ : Tendsto (fun m => (J m : ℝ) / h m) atTop atTop) :
    Tendsto (fun m => cutSum (β m) (c m) b (h m) (J m)) atTop (𝓝 (cutLimit β₀ c₀ b)) := by
  set x : ℕ → ℝ := fun m => c m * h m / b with hx
  have hxt : Tendsto x atTop atTop := (hc.pos_mul_atTop hc₀ hh).atTop_div_const hb
  set n : ℕ → ℕ := fun m => ⌊x m⌋₊ with hn
  have hnt : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hxt
  have hr : Tendsto (fun m => (n m : ℝ) / h m) atTop (𝓝 (c₀ / b)) := by
    have h₁ : Tendsto (fun m => (n m : ℝ) / x m * (c m / b)) atTop (𝓝 (1 * (c₀ / b))) :=
      ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hxt).mul (hc.div_const b)
    rw [one_mul] at h₁
    refine h₁.congr' ?_
    filter_upwards [hh.eventually_gt_atTop 0, hc.eventually_const_lt hc₀] with m h₂ h₃
    simp only [hx]
    field_simp
  have hrpos : 0 < c₀ / b := div_pos hc₀ hb
  have hterm : ∀ s : ℝ, 0 < s - β₀ → Tendsto (fun m => ((n m : ℝ) / h m) ^ (s - β m) *
      (powerSum (s - β m - 1) (n m) / (n m : ℝ) ^ (s - β m))) atTop
        (𝓝 ((c₀ / b) ^ (s - β₀) * (1 / (s - β₀)))) := fun s hs =>
    (hr.rpow (hβ.const_sub s) (Or.inl hrpos.ne')).mul (powerSum_moving hs (hβ.const_sub s) hnt)
  have hlim := (((hc.pow 2).mul (hterm 1 (by linarith))).sub
    (((hc.const_mul 2).mul_const b).mul (hterm 2 (by linarith)))).add
      ((tendsto_const_nhds (x := b ^ 2)).mul (hterm 3 (by linarith)))
  rw [cutLimit_expand hβ₀ hc₀ hb] at hlim
  refine hlim.congr' ?_
  filter_upwards [hh.eventually_gt_atTop 0, hc.eventually_const_lt hc₀,
    hc.eventually_lt_const (by linarith : c₀ < 2 * c₀), hJ.eventually_ge_atTop (2 * c₀ / b),
    hnt.eventually_gt_atTop 0] with m h₁ h₂ h₃ h₄ h₅
  refine (cutSum_expand h₁ hb h₂ ?_ h₅).symm
  refine Nat.cast_le.mp (le_trans (Nat.floor_le (by positivity)) ?_ : ((n m : ℕ) : ℝ) ≤ J m)
  rw [div_le_div_iff₀ hb h₁] at h₄
  rw [div_le_iff₀ hb]
  nlinarith

/-! ### One power -/

/-- The least total price for the power described by `q` at the target `c h(q) / m`. -/
def singleCost (m : ℕ) (q c : ℝ) : ℝ :=
  frontier m (famNorm fun _ : Unit => q) (famTarget m (fun _ => q) fun _ => c)

/-- The ranks part of the least total price. -/
def singleSum (m : ℕ) (q c B : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
    topPrice m (famNorm fun _ : Unit => q) (famTarget m (fun _ => q) fun _ => c) B j

theorem singleSum_eq {m : ℕ} (hm : 0 < m) {q c B : ℝ} (hq : 0 ≤ q) (hB : 0 < B) :
    singleSum m q c B = 1 / (4 * B) * (span m q ^ (-q) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      (j:ℝ) ^ (q - 1) * max 0 (c - B * (j - (j:ℝ) ^ (1 - q)) / span m q) ^ 2) := by
  unfold singleSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ : topPrice m (famNorm fun _ : Unit => q) (famTarget m (fun _ => q) fun _ => c) B j =
      price m (famNorm fun _ : Unit => q) (famTarget m (fun _ => q) fun _ => c) B () j :=
    ciSup_unique
  rw [h₁, price_fam (q := fun _ : Unit => q) (c := fun _ => c) (l := ()) hm hq hB
    (Finset.mem_Icc.mp hj).1]
  ring

section moving
variable {M : ℕ → ℕ} {q : ℕ → ℝ} {q₀ q₁ B : ℝ}

theorem span_moving (hM : Tendsto M atTop atTop) (h₀ : ∀ k, 0 ≤ q k) (h₁ : ∀ k, q k ≤ 1) :
    Tendsto (fun k => span (M k) (q k)) atTop atTop := by
  have h₂ : Tendsto (fun k => (M k : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hM)
  refine tendsto_atTop_mono' _ ?_ h₂
  filter_upwards [hM.eventually_ge_atTop 1] with k hk
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (one_div_le_one_div_of_le (by linarith [h₀ k]) (by linarith [h₁ k]))

theorem sqrt_moving (hM : Tendsto M atTop atTop) (hq₁ : 0 < q₁) (h₀ : ∀ k, q₁ ≤ q k) :
    Tendsto (fun k => (Nat.sqrt (M k) : ℝ) / span (M k) (q k)) atTop atTop := by
  have hMr : Tendsto (fun k => (M k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hδ : 0 < 1 / 2 - 1 / (2 + q₁) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h₂ : Tendsto (fun k => (M k : ℝ) ^ (1 / 2 - 1 / (2 + q₁)) * (1 / 2)) atTop atTop :=
    ((tendsto_rpow_atTop hδ).comp hMr).atTop_mul_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h₂
  filter_upwards [hM.eventually_ge_atTop 4] with k hk
  have hk₁ : (4:ℝ) ≤ M k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < M k := by linarith
  have h₃ : √(M k : ℝ) ≤ Nat.sqrt (M k) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast (Nat.lt_succ_sqrt' (M k)).le
  have h₄ : 2 ≤ √(M k : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have h₅ : (M k : ℝ) ^ (1 / 2 : ℝ) * (1 / 2) ≤ Nat.sqrt (M k) := by
    rw [← Real.sqrt_eq_rpow]; linarith
  have hs := span_pos (show 0 < M k by omega) (q k)
  rw [le_div_iff₀ hs]
  refine le_trans ?_ h₅
  have h₆ : (M k : ℝ) ^ (1 / 2 - 1 / (2 + q₁)) * span (M k) (q k) ≤ (M k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [span, ← Real.rpow_add hk₀]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have := one_div_le_one_div_of_le (by linarith : 0 < 2 + q₁) (by linarith [h₀ k] :
      2 + q₁ ≤ 2 + q k)
    linarith
  linarith

theorem singleSum_tendsto (hM : Tendsto M atTop atTop) (hq₁ : 0 < q₁) (h₀ : ∀ k, q₁ ≤ q k)
    (h₁ : ∀ k, q k ≤ 1) (hq : Tendsto q atTop (𝓝 q₀)) (hB : 0 < B) :
    Tendsto (fun k => singleSum (M k) (q k) 1 B) atTop (𝓝 (powerTerm (1 - q₀) 1 B)) := by
  have hq₀ : q₁ ≤ q₀ := ge_of_tendsto' hq h₀
  have hq₀' : 0 < q₀ := hq₁.trans_le hq₀
  have hh := span_moving hM (fun k => hq₁.le.trans (h₀ k)) h₁
  have hJ := sqrt_moving hM hq₁ h₀
  have hβ : Tendsto (fun k => 1 - q k) atTop (𝓝 (1 - q₀)) := hq.const_sub 1
  have hβ₀ : 1 - q₀ < 1 := by linarith
  have hterm : 1 / (4 * B) * cutLimit (1 - q₀) 1 B = powerTerm (1 - q₀) 1 B := by
    rw [powerTerm, if_neg hβ₀.ne, cutLimit, Real.div_rpow zero_le_one hB.le]
    have e : B ^ (3 - (1 - q₀)) = B ^ (2 - (1 - q₀)) * B := by
      rw [← Real.rpow_add_one hB.ne']; congr 1; ring
    have : B ^ (2 - (1 - q₀)) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have h₃ : 1 - (1 - q₀) ≠ 0 := by linarith
    have h₄ : 2 - (1 - q₀) ≠ 0 := by linarith
    have h₅ : 3 - (1 - q₀) ≠ 0 := by linarith
    rw [e]
    field_simp
    ring
  have hcut : ∀ k c b, cutSum (1 - q k) c b (span (M k) (q k)) (Nat.sqrt (M k)) =
      span (M k) (q k) ^ (-q k) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt (M k)), (j:ℝ) ^ (q k - 1) *
        max 0 (c - b * j / span (M k) (q k)) ^ 2 := by
    intro k c b
    unfold cutSum
    rw [show 1 - q k - 1 = -q k by ring, show -(1 - q k) = q k - 1 by ring]
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h₂ := (cutSum_moving hβ₀ hβ hh (tendsto_const_nhds (x := (1:ℝ))) one_pos hB hJ).const_mul
      (1 / (4 * B))
    rw [hterm] at h₂
    filter_upwards [h₂.eventually_const_lt hx, hh.eventually_gt_atTop 0, hM.eventually_gt_atTop 0]
      with k e₂ e₃ hm
    rw [singleSum_eq hm (hq₁.le.trans (h₀ k)) hB]
    refine e₂.trans_le ?_
    rw [hcut]
    gcongr with j hj
    have : (0:ℝ) ≤ (j:ℝ) ^ (1 - q k) := by positivity
    linarith
  · have hcont : Tendsto (fun θ : ℝ => 1 / (4 * B) * cutLimit (1 - q₀) 1 (B * (1 - θ)))
        (𝓝[>] 0) (𝓝 (powerTerm (1 - q₀) 1 B)) := by
      rw [← hterm]
      have h₂ : ContinuousAt (fun θ : ℝ => 1 / (4 * B) * cutLimit (1 - q₀) 1 (B * (1 - θ))) 0 := by
        unfold cutLimit
        refine continuousAt_const.mul (((by fun_prop :
          ContinuousAt (fun θ : ℝ => (B * (1 - θ)) ^ 2) 0).mul ?_).mul continuousAt_const)
        refine ContinuousAt.rpow_const ?_ (Or.inl ?_)
        · exact continuousAt_const.div (by fun_prop) (by simpa using hB.ne')
        · simpa using hB.ne'
      have h₃ := h₂.tendsto
      simp only [sub_zero, mul_one] at h₃
      exact h₃.mono_left nhdsWithin_le_nhds
    obtain ⟨θ, hθx, hθ₀, hθ₁⟩ := ((hcont.eventually_lt_const hx).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    obtain ⟨K, hK₀, hK⟩ := rpow_le_small (β := 1 - q₁) (by linarith [h₀ 0, h₁ 0]) (by linarith) hθ₀
    have hcm : Tendsto (fun k => 1 + B * K / span (M k) (q k)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hh.const_div_atTop (B * K))
    have hb : 0 < B * (1 - θ) := mul_pos hB (by linarith)
    have h₂ := (cutSum_moving hβ₀ hβ hh hcm one_pos hb hJ).const_mul (1 / (4 * B))
    filter_upwards [h₂.eventually_lt_const hθx, hh.eventually_gt_atTop 0, hM.eventually_gt_atTop 0]
      with k e₂ e₃ hm
    rw [singleSum_eq hm (hq₁.le.trans (h₀ k)) hB]
    refine lt_of_le_of_lt ?_ e₂
    rw [hcut]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j hj => ?_) (by positivity)) (by positivity)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl ?_) 2) (by positivity)
    have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have h₃ := hK j (by linarith)
    have h₅ : (j:ℝ) ^ (1 - q k) ≤ (j:ℝ) ^ (1 - q₁) :=
      Real.rpow_le_rpow_of_exponent_le hj₁ (by linarith [h₀ k])
    have h₄ : B * (1 - θ) * j / span (M k) (q k) - B * K / span (M k) (q k) ≤
        B * (j - (j:ℝ) ^ (1 - q k)) / span (M k) (q k) := by
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ e₃.le
      nlinarith
    linarith

theorem singleCost_tendsto (hM : Tendsto M atTop atTop) (hq₁ : 0 < q₁) (h₀ : ∀ k, q₁ ≤ q k)
    (h₁ : ∀ k, q k ≤ 1) (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun k => singleCost (M k) (q k) 1) atTop (𝓝 (1 / powerBest (1 - q₀))) := by
  have hq₀ : 0 < q₀ := hq₁.trans_le (ge_of_tendsto' hq h₀)
  have hβ₀ : 1 - q₀ < 1 := by linarith
  rw [← powerLimit_single hβ₀]
  have hs : ∀ k, Scales (famNorm fun _ : Unit => q k) := fun k =>
    fam_unit_scales (hq₁.le.trans (h₀ k)) (h₁ k)
  have hatt : ∀ k, Attained (M k) (famNorm fun _ : Unit => q k)
      (famTarget (M k) (fun _ => q k) fun _ => 1) := fun k => attained_of_finite
  have hone : ∀ B, ∑ _l : Unit, powerTerm (1 - q₀) 1 B = powerTerm (1 - q₀) 1 B := fun B => by simp
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h₂ := inf_lower (S := fun k B => singleSum (M k) (q k) 1 B)
      (S₀ := fun B => powerTerm (1 - q₀) 1 B)
      (Λ := powerLimit (fun _ : Unit => 1 - q₀) fun _ => 1) ?_ ?_
      (fun B hB => singleSum_tendsto hM hq₁ h₀ h₁ hq hB)
      (fun B hB => hone B ▸ powerLimit_le (fun _ => hβ₀.le) (fun _ => one_pos) hB)
      (half_pos (sub_pos.mpr hx))
    · filter_upwards [h₂] with k hk
      have := le_frontier (m := M k) (a := famNorm fun _ : Unit => q k)
        (t := famTarget (M k) (fun _ => q k) fun _ => 1) fun B hB => hk B hB
      unfold singleCost
      linarith
    · filter_upwards [hM.eventually_gt_atTop 0] with k hm B B' hB hBB
      exact Finset.sum_le_sum fun j hj =>
        (hatt k).top_antitone (hs k) hm hB hBB (Finset.mem_Icc.mp hj).1
    · refine Eventually.of_forall fun k B hB => Finset.sum_nonneg fun j hj => ?_
      exact (hatt k).top_nonneg (hs k) hB (Finset.mem_Icc.mp hj).1
  · obtain ⟨B, hB⟩ := exists_lt_of_ciInf_lt hx
    rw [hone] at hB
    have h₂ := (tendsto_const_nhds (x := (B:ℝ))).add (singleSum_tendsto hM hq₁ h₀ h₁ hq B.2)
    filter_upwards [h₂.eventually_lt_const hB] with k hk
    exact ((hatt k).frontier_le (hs k) B.2).trans_lt hk

end moving

/-! ### The constant of one power -/

theorem powerBest_continuousAt {q : ℝ} (hq : 0 < q) :
    ContinuousAt (fun q : ℝ => powerBest (1 - q)) q := by
  have e : (fun q : ℝ => powerBest (1 - q)) = fun q : ℝ =>
      ((2 - (1 - q)) ^ (2 - (1 - q)) / (1 / (2 * (1 - (1 - q)) * (2 - (1 - q)) * (3 - (1 - q))) *
        (3 - (1 - q)) ^ (3 - (1 - q)))) ^ (1 / (3 - (1 - q))) := by
    funext q; rfl
  rw [e]
  have h₁ : ContinuousAt (fun q : ℝ => (2 - (1 - q)) ^ (2 - (1 - q))) q :=
    ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl (by linarith))
  have h₂ : ContinuousAt (fun q : ℝ => (3 - (1 - q)) ^ (3 - (1 - q))) q :=
    ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl (by linarith))
  have hd : 0 < 2 * (1 - (1 - q)) * (2 - (1 - q)) * (3 - (1 - q)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h₃ : ContinuousAt (fun q : ℝ => 1 / (2 * (1 - (1 - q)) * (2 - (1 - q)) * (3 - (1 - q)))) q :=
    continuousAt_const.div (by fun_prop) hd.ne'
  have hp₁ : 0 < (2 - (1 - q)) ^ (2 - (1 - q)) := Real.rpow_pos_of_pos (by linarith) _
  have hp₂ : 0 < (3 - (1 - q)) ^ (3 - (1 - q)) := Real.rpow_pos_of_pos (by linarith) _
  have hp₃ := one_div_pos.mpr hd
  refine ContinuousAt.rpow (h₁.div (h₃.mul h₂) (mul_pos hp₃ hp₂).ne')
    (continuousAt_const.div (by fun_prop) (by linarith)) (Or.inl ?_)
  exact (div_pos hp₁ (mul_pos hp₃ hp₂)).ne'

/-- Away from exponent one the least cost converges uniformly. -/
theorem singleCost_uniform {q₁ ε : ℝ} (hq₁ : 0 < q₁) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ q : ℝ,
    q₁ ≤ q → q ≤ 1 → |singleCost m q 1 - 1 / powerBest (1 - q)| < ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  push Not at hbad
  choose q h₁ h₂ h₃ using hbad
  obtain ⟨q₀, hq₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (fun k => (⟨h₁ k, h₂ k⟩ : q k ∈ Set.Icc q₁ 1))
  have hq₀' : 0 < q₀ := hq₁.trans_le hq₀.1
  have A := singleCost_tendsto (M := φ ∘ ψ) (q := q ∘ ψ)
    (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hq₁ (fun k => h₁ _) (fun k => h₂ _) hlim
  have C : Tendsto (fun k => 1 / powerBest (1 - (q ∘ ψ) k)) atTop (𝓝 (1 / powerBest (1 - q₀))) :=
    tendsto_const_nhds.div ((powerBest_continuousAt hq₀').tendsto.comp hlim)
      (powerBest_pos (by linarith)).ne'
  have D := (A.sub C).abs
  rw [sub_self, abs_zero] at D
  obtain ⟨k, hk⟩ := (D.eventually_lt_const hε).exists
  exact absurd hk (not_lt.mpr (h₃ (ψ k)))

/-- Near exponent one the constant is asymptotic to `√q`. -/
theorem powerBest_near : Tendsto (fun q : ℝ => powerBest (1 - q) / √q) (𝓝[>] 0) (𝓝 1) := by
  have h₁ : Tendsto (fun q : ℝ => Real.log q * q) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_log_mul_rpow_nhdsGT_zero one_pos
    simpa using this
  have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun q : ℝ => Real.exp (Real.log q * q * (-1 / (2 * (2 + q))))) (𝓝[>] 0)
      (𝓝 1) := by
    have h₃ : Tendsto (fun q : ℝ => -1 / (2 * (2 + q))) (𝓝[>] 0) (𝓝 (-1 / (2 * (2 + 0)))) :=
      tendsto_const_nhds.div ((hid.const_add 2).const_mul 2) (by norm_num)
    have h₄ := (Real.continuous_exp.tendsto _).comp (h₁.mul h₃)
    simpa [Function.comp_def] using h₄
  have h₅ : Tendsto (fun q : ℝ => (2 * (1 + q) ^ (2 + q) / (2 + q) ^ (1 + q)) ^ (1 / (2 + q)))
      (𝓝[>] 0) (𝓝 1) := by
    have h₆ : ContinuousAt (fun q : ℝ => (2 * (1 + q) ^ (2 + q) / (2 + q) ^ (1 + q)) ^
        (1 / (2 + q))) 0 := by
      refine ContinuousAt.rpow (ContinuousAt.div (continuousAt_const.mul
        (ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl (by norm_num))))
        (ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl (by norm_num))) ?_)
        (continuousAt_const.div (by fun_prop) (by norm_num)) (Or.inl ?_)
      · norm_num
      · norm_num
    have h₇ := h₆.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h₇
  have h₈ := h₂.mul h₅
  rw [one_mul] at h₈
  refine h₈.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq₀ : 0 < q := hq
  have hs : 0 < √q := Real.sqrt_pos.mpr hq₀
  have hG : 0 < 2 * (1 + q) ^ (2 + q) / (2 + q) ^ (1 + q) := by positivity
  have e₁ : powerBest (1 - q) = (q * (2 * (1 + q) ^ (2 + q) / (2 + q) ^ (1 + q))) ^
      (1 / (2 + q)) := by
    unfold powerBest powerI
    rw [show 3 - (1 - q) = 2 + q by ring, show 2 - (1 - q) = 1 + q by ring,
      show 1 - (1 - q) = q by ring]
    congr 1
    have e₂ : (1 + q) ^ (2 + q) = (1 + q) ^ (1 + q) * (1 + q) := by
      rw [← Real.rpow_add_one (by linarith)]; congr 1; ring
    have e₃ : (2 + q) ^ (2 + q) = (2 + q) ^ (1 + q) * (2 + q) := by
      rw [← Real.rpow_add_one (by linarith)]; congr 1; ring
    rw [e₂, e₃]
    have : (2 + q) ^ (1 + q) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp
  rw [e₁, Real.mul_rpow hq₀.le hG.le, mul_div_right_comm (q ^ _)]
  congr 1
  rw [eq_div_iff hs.ne', Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq₀, Real.rpow_def_of_pos hq₀,
    ← Real.exp_add]
  congr 1
  field_simp
  ring

/-! ### The target -/

/-- The least cost is homogeneous in the target. -/
theorem singleCost_homogeneous {m : ℕ} (hm : 0 < m) {q c : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hc : 0 < c) : singleCost m q c = c * singleCost m q 1 := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → singleCost m q (y * x) ≤ y * singleCost m q x := by
    intro x y hx hy
    rw [← div_le_iff₀' hy]
    refine le_frontier fun B hB => ?_
    rw [div_le_iff₀' hy]
    refine (attained_of_finite.frontier_le (fam_unit_scales hq hq₁) (mul_pos hy hB)).trans
      (le_of_eq ?_)
    have h₁ := singleSum_eq (c := y * x) hm hq (mul_pos hy hB)
    have h₂ := singleSum_eq (c := x) hm hq hB
    change y * B + singleSum m q (y * x) (y * B) = y * (B + singleSum m q x B)
    rw [h₁, h₂, mul_add]
    congr 1
    have h₃ : ∀ j : ℕ, max 0 (y * x - y * B * (j - (j:ℝ) ^ (1 - q)) / span m q) =
        y * max 0 (x - B * (j - (j:ℝ) ^ (1 - q)) / span m q) := fun j => by
      rw [mul_max_of_nonneg _ _ hy.le, mul_zero]; congr 1; ring
    simp only [h₃, mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  refine le_antisymm ?_ ?_
  · have := key 1 c one_pos hc
    rwa [mul_one] at this
  · have := key c c⁻¹ hc (inv_pos.mpr hc)
    rw [inv_mul_cancel₀ hc.ne', inv_mul_eq_div, le_div_iff₀' hc] at this
    exact this

theorem singleCost_pos {m : ℕ} (hm : 2 ≤ m) {q c : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hc : 0 < c) :
    0 < singleCost m q c := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs := span_pos (show 0 < m by omega) q
  exact (target_le (attained_of_finite (L := Unit)) (fam_unit_scales hq hq₁) hm ()
    (by unfold famTarget; positivity)).1

/-- The target `c_m(q)` of the paper. -/
def singleTarget (m : ℕ) (q : ℝ) : ℝ := 1 / singleCost m q 1

/-- The least cost at the target `c h(q) / m` equals one exactly for `c = c_m(q)`. -/
theorem singleTarget_iff {m : ℕ} (hm : 2 ≤ m) {q c : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hc : 0 < c) :
    singleCost m q c = 1 ↔ c = singleTarget m q := by
  rw [singleCost_homogeneous (by omega) hq hq₁ hc, singleTarget,
    eq_div_iff (singleCost_pos hm hq hq₁ one_pos).ne']

theorem singleTarget_pos {m : ℕ} (hm : 2 ≤ m) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    0 < singleTarget m q := one_div_pos.mpr (singleCost_pos hm hq hq₁ one_pos)

theorem singleCost_eq {m : ℕ} (hm : 2 ≤ m) {q c : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hc : 0 < c) :
    singleCost m q c = c / singleTarget m q := by
  rw [singleCost_homogeneous (by omega) hq hq₁ hc, singleTarget, div_div_eq_mul_div, div_one]

/-- **The first estimate in (poweruniform).** The squared target is `O(q + 1 / log m)`, uniformly
for all powers. -/
theorem singleTarget_bound : ∃ C, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
    singleTarget m q ^ 2 ≤ C * (q + 1 / Real.log m) := by
  obtain ⟨q₁, hq₁, hq₁', hself⟩ := self_power (δ := 1) (ε := 1 / 10) one_pos (by norm_num)
  refine ⟨256 + 128 / q₁, by positivity, ?_⟩
  filter_upwards [single_far (half_pos hq₁), eventually_ge_atTop 2,
    log_large.eventually_ge_atTop (2 / q₁)] with m hfar hm hlog q hq hq'
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hinv : 1 / Real.log m ≤ q₁ / 2 := by
    rw [div_le_div_iff₀ hl (by norm_num)]
    rw [div_le_iff₀ hq₁] at hlog
    linarith
  have hT := singleTarget_pos hm hq hq'
  have hpos : 0 < 1 / Real.log m := by positivity
  rcases le_total q (q₁ / 2) with h | h
  · set Q := q + 1 / Real.log m with hQ
    have hQ₀ : 0 < Q := by positivity
    have hQ₁ : Q ≤ q₁ := by linarith
    have hs : √Q ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hs₀ : 0 < √Q := Real.sqrt_pos.mpr hQ₀
    have h₀ : 1 ≤ singleCost m q (16 * √Q) := by
      refine unit_frontier hq hq' le_rfl fun B hB hB₁ => ?_
      have h₁ := price_sum_ge (q := fun _ : Unit => q) (c := fun _ => 16 * √Q) (l := ())
        (δ := 1 / 2) (κ := √Q) (q' := Q) (by omega : 0 < m) hq hB hB₁ (by norm_num) (by positivity)
        (by linarith) hQ₀ (by linarith) hs₀ (by linarith) (by linarith)
      have h₂ := hself Q hQ₀ hQ₁
      rw [one_mul] at h₂
      have h₃ : span m q ^ (-Q) ≤ 3 / 4 := by
        refine (span_small (by omega) hq hq' hQ₀.le).trans ?_
        have h₅ : 1 / 3 ≤ Q * Real.log m / 3 := by
          have : 1 ≤ Q * Real.log m := by
            rw [hQ, add_mul, one_div_mul_cancel hl.ne']
            linarith [mul_nonneg hq hl.le]
          linarith
        have h₆ : 4 / 3 ≤ Real.exp (Q * Real.log m / 3) := by
          linarith [Real.add_one_le_exp (Q * Real.log m / 3)]
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) h₆).trans (by norm_num)
      have h₄ : 1 ≤ 1 / (4 * B) * ((1 - 1 / 2) ^ 2 * (16 * √Q) ^ 2) *
          ((√Q ^ Q - span m q ^ (-Q)) / Q) := by
        rw [mul_pow, Real.sq_sqrt hQ₀.le]
        have h₅ : 1 / (4 * B) * ((1 - 1 / 2) ^ 2 * (16 ^ 2 * Q)) *
            ((√Q ^ Q - span m q ^ (-Q)) / Q) = 16 / B * (√Q ^ Q - span m q ^ (-Q)) := by
          field_simp; ring
        rw [h₅]
        have h₆ : 16 ≤ 16 / B := by rw [le_div_iff₀ hB]; linarith
        nlinarith
      linarith
    rw [singleCost_eq hm hq hq' (by positivity), one_le_div hT] at h₀
    have h₁ := pow_le_pow_left₀ hT.le h₀ 2
    rw [mul_pow, Real.sq_sqrt hQ₀.le] at h₁
    have : 0 ≤ 128 / q₁ * Q := by positivity
    linarith
  · have h₀ : 1 ≤ singleCost m q 8 := hfar q h hq'
    rw [singleCost_eq hm hq hq' (by norm_num), one_le_div hT] at h₀
    have h₁ := pow_le_pow_left₀ hT.le h₀ 2
    have h₂ : 64 ≤ 128 / q₁ * q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq₁]; linarith
    have h₃ : 0 ≤ 128 / q₁ * (1 / Real.log m) := by positivity
    have h₄ : 0 ≤ 256 * (q + 1 / Real.log m) := by positivity
    have h₅ : (256 + 128 / q₁) * (q + 1 / Real.log m) = 256 * (q + 1 / Real.log m) +
        128 / q₁ * q + 128 / q₁ * (1 / Real.log m) := by ring
    rw [h₅]
    linarith

/-- **The second estimate in (poweruniform).** Uniformly for `(log m) ^ (-1/3) ≤ q ≤ 1` the target is
asymptotic to the constant `c(q)` of the corollary on power norms. -/
theorem singleTarget_asymptotic {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ q : ℝ,
    Real.log m ^ (-(1 / 3) : ℝ) ≤ q → q ≤ 1 →
      |singleTarget m q / powerBest (1 - q) - 1| ≤ ε := by
  obtain ⟨δ, hδ, hδε, hδ₁⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε / 12 ∧ δ ≤ 1 / 12 :=
    ⟨min (ε / 12) (1 / 12), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨q₁, hq₁, hq₁', hmid⟩ := single_middle hδ (by linarith)
  have hnear := (powerBest_near.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1)
    (by linarith : (1:ℝ) < 1 + δ)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨r, hr, hnear⟩ := hnear
  set b := min q₁ (r / 2) with hb
  have hb₀ : 0 < b := by positivity
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc b 1)
    (f := fun q : ℝ => powerBest (1 - q)) fun q hq =>
      (powerBest_continuousAt (hb₀.trans_le hq.1)).continuousWithinAt
  have hK₀ : 0 < |K| + 1 := by positivity
  filter_upwards [hmid, singleCost_uniform hb₀ (show 0 < δ / (|K| + 1) by positivity),
    eventually_ge_atTop 2] with m hmid hunif hm q hq hq'
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hq₀ : 0 < q := (Real.rpow_pos_of_pos hl _).trans_le hq
  have hT := singleTarget_pos hm hq₀.le hq'
  have hP := powerBest_pos (β := 1 - q) (by linarith)
  -- the product of the cost at one and the constant is close to one
  have key : |singleCost m q 1 * powerBest (1 - q) - 1| ≤ 3 * δ := by
    rcases le_total q b with h | h
    · have hs : 0 < √q := Real.sqrt_pos.mpr hq₀
      obtain ⟨h₁, h₂⟩ := hmid q hq (h.trans (min_le_left _ _))
      change 1 - δ ≤ singleCost m q √q at h₁
      change singleCost m q √q ≤ 1 at h₂
      rw [singleCost_homogeneous (by omega) hq₀.le hq' hs] at h₁ h₂
      obtain ⟨h₃, h₄⟩ := hnear (y := q) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hq₀]
        linarith [h.trans (min_le_right _ _)]) hq₀
      have e : singleCost m q 1 * powerBest (1 - q) =
          (√q * singleCost m q 1) * (powerBest (1 - q) / √q) := by field_simp
      rw [e, abs_le]
      constructor
      · nlinarith
      · nlinarith
    · have h₁ := hunif q h hq'
      have h₂ := hK q ⟨h, hq'⟩
      rw [Real.norm_eq_abs, abs_of_pos hP] at h₂
      have e : singleCost m q 1 * powerBest (1 - q) - 1 =
          (singleCost m q 1 - 1 / powerBest (1 - q)) * powerBest (1 - q) := by field_simp
      rw [e, abs_mul, abs_of_pos hP]
      have h₃ : powerBest (1 - q) ≤ |K| + 1 := h₂.trans ((le_abs_self K).trans (by linarith))
      calc _ ≤ δ / (|K| + 1) * (|K| + 1) := mul_le_mul h₁.le h₃ hP.le (by positivity)
        _ = δ := by field_simp
        _ ≤ 3 * δ := by linarith
  have hC := singleCost_pos hm hq₀.le hq' one_pos
  set x := singleCost m q 1 * powerBest (1 - q) with hx
  have hx₀ : 0 < x := by positivity
  have e : singleTarget m q / powerBest (1 - q) - 1 = (1 - x) / x := by
    rw [singleTarget, div_div, ← hx]; field_simp
  rw [e, abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀, abs_sub_comm]
  have h₁ := abs_le.mp key
  have h₂ : 3 / 4 ≤ x := by linarith [h₁.1]
  have h₃ : ε * (3 / 4) ≤ ε * x := mul_le_mul_of_nonneg_left h₂ hε.le
  linarith

end Voting
#print axioms Voting.singleTarget_bound
#print axioms Voting.singleTarget_asymptotic
