import NormUpper
import NormLower

/-! # Theorem 20: unrestricted rules for symmetric norms -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The rank `⌊√m / (log m)³⌋`. -/
def shortLen (m : ℕ) : ℕ := ⌊√(m:ℝ) / Real.log m ^ 3⌋₊
/-- The rank `⌈√m (log m)³⌉`. -/
def longLen (m : ℕ) : ℕ := ⌈√(m:ℝ) * Real.log m ^ 3⌉₊

/-- The reciprocal of the total utility of a flat prefix. -/
def SymNorm.ratio {m : ℕ} (N : SymNorm m) (j : ℕ) : ℝ := N.prefixNorm j / j

section
variable {m : ℕ} [NeZero m] {Λ : Type*}

theorem mixed_ratio (N : Λ → SymNorm m) {d : Λ → ℝ} (hd₀ : ∀ l, 0 < d l) (hd : ∀ l, d l ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) : Mixed (fun l => (N l).prefixNorm) d fun l => (N l).ratio K where
  scales := SymNorm.scales N
  pos l := (hd₀ l).le
  le_one := hd
  ratio_pos l := div_pos ((N l).prefixNorm_pos hK) (by exact_mod_cast hK)
  ratio_le l := div_le_one_of_le₀ ((SymNorm.scales N).le_self l hK) (Nat.cast_nonneg K)

variable [Fintype Λ] [Nonempty Λ]

omit [NeZero m] in
/-- One step at the second rank already has value `1/8`. -/
theorem mixValue_ge {a : Λ → ℕ → ℝ} {d α : Λ → ℝ} (h : Mixed a d α) (hd : ∃ l, d l = 1)
    (hm : 2 ≤ m) : 1 / 8 ≤ mixValue a d α m := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine le_trans ?_ (h.at_le h0 m)
  obtain ⟨l, hl⟩ := hd
  have hR := (h.reward h0).skip
  let x : ℕ → ℝ := fun j => if j = 0 then 1 / 2 else 0
  have hx : ∀ j, 0 ≤ x j := fun j => by simp only [x]; split_ifs <;> norm_num
  have h₁ := (hR.value_mono le_rfl (show 1 ≤ m - 1 by omega)).trans' (hR.le_value le_rfl 1 x hx)
  have h₂ : score (fun j => mixReward a d α 0 (j + 1)) 1 x = 1 / 2 * mixReward a d α 0 1 (1 / 2) := by
    simp [score, cum_zero, x]
  have h₃ := manyReward_ge (mixCap a α 0) d l 1 (1 / 2)
  have h₄ : (1:ℝ) / 2 ≤ mixCap a α 0 l 1 := by
    have h₅ : a l 2 ≤ 2 := by exact_mod_cast h.scales.le_self l (one_le_two)
    have : blend (α l) 0 = 1 := by simp [blend]
    rw [mixCap, this, div_one]
    exact one_div_le_one_div_of_le (h.scales.pos l one_le_two) h₅
  have h₅ : (1:ℝ) / 4 ≤ mixReward a d α 0 1 (1 / 2) := by
    refine le_trans ?_ h₃
    rw [capReward, hl, max_eq_left (by norm_num)]
    linarith
  rw [h₂] at h₁
  unfold mixAt
  linarith

omit [Fintype Λ] in
/-- A measure of mass at most `M` that meets every target gives a lottery. -/
theorem lottery_of_measure {n : ℕ} {D : Λ → Domain m} {P : Profile n m} {μ : Fin m → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) {M : ℝ} (hM : 0 < M) (hs : ∑ a, μ a ≤ M) {d : Λ → ℝ} (hd : ∀ l, 0 < d l)
    (h : ∀ l (u : Fin n → Util m), Admissible (D l) P u → ∀ a, d l * welfare u a ≤ expected μ u) :
    ∃ q, Lottery q ∧ ∀ l (u : Fin n → Util m), Admissible (D l) P u →
      ∀ a, welfare u a ≤ M / d l * expected q u := by
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  let ν : Fin m → ℝ := fun a => μ a + (M - ∑ a, μ a) * uniform m a
  have hν : ∀ a, 0 ≤ ν a := fun a =>
    add_nonneg (hμ a) (mul_nonneg (sub_nonneg.mpr hs) (uniform_lottery.1 a))
  have hνs : ∑ a, ν a = M := by
    simp only [ν]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, uniform_lottery.2]; ring
  have key := fun l => normalize (D := D l) (P := P) hν hM hνs
  refine ⟨_, (key l₀).1, fun l u hu a => (key l).2 _ (hd l) u hu a ((h l u hu a).trans ?_)⟩
  rw [expected_add, expected_smul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs)
    (expected_nonneg hu uniform_lottery.1))

end

/-! ### Numbers for large `m` -/

theorem sqrt_tendsto : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem log_tendsto : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sqrt_add_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  linarith [add_sq (√x) (√y), Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- Powers of the logarithm are small against the square root. -/
theorem log_cube_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, Real.log (m:ℝ) ^ 3 ≤ c * √(m:ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).def (c := c / 8) (by positivity)
  filter_upwards [sqrt_tendsto.eventually h, eventually_ge_atTop 1] with m hm h₁
  have h₂ : Real.log (m:ℝ) = 2 * Real.log (√(m:ℝ)) := by
    rw [Real.log_sqrt (Nat.cast_nonneg m)]; ring
  have h₃ : 0 ≤ Real.log (√(m:ℝ)) := Real.log_nonneg (Real.one_le_sqrt.mpr (by exact_mod_cast h₁))
  rw [Real.norm_of_nonneg (pow_nonneg h₃ 3), id, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hm
  rw [h₂, mul_pow]
  linarith

/-- The upper estimate. -/
theorem upper_numbers {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, 1 ≤ shortLen m ∧
    0 < 1 / (√(m:ℝ) * Real.log m) ∧ ∀ q : ℝ, 1 / 4 ≤ q → q ≤ 1 →
      √(m:ℝ) * q + (q ^ 2 / (√(m:ℝ) * q) + 1 / (√(m:ℝ) * Real.log m)) *
        (m + shortLen m / (1 / (√(m:ℝ) * Real.log m))) ≤ (2 * q + ε) * √(m:ℝ) := by
  filter_upwards [log_cube_small one_pos, log_tendsto.eventually_ge_atTop (1 + 3 / ε),
    eventually_ge_atTop 1] with m h₁ h₂ hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set s := √(m:ℝ) with hs
  set w := Real.log (m:ℝ) with hw
  have hsp : 0 < s := Real.sqrt_pos.mpr hmR
  have hs2 : (m:ℝ) = s * s := (Real.mul_self_sqrt hmR.le).symm
  have h3 : 0 < 3 / ε := by positivity
  have hw1 : 1 ≤ w := by linarith
  have hwp : 0 < w := by linarith
  have hK₁ : 1 ≤ s / w ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hK₂ : (shortLen m : ℝ) ≤ s / w ^ 3 := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor (by exact_mod_cast hK₁), by positivity, fun q hq hq₁ => ?_⟩
  have hqp : 0 < q := by linarith
  set K : ℝ := (shortLen m : ℝ)
  have hK₀ : 0 ≤ K := Nat.cast_nonneg _
  have e : s * q + (q ^ 2 / (s * q) + 1 / (s * w)) * (m + K / (1 / (s * w))) =
      2 * q * s + q * (K * w) + s / w + K := by
    rw [hs2]; field_simp; ring
  rw [e]
  have b₁ : K ≤ s / w := hK₂.trans (div_le_div_of_nonneg_left hsp.le hwp (le_self_pow₀ hw1 (by norm_num)))
  have b₂ : K * w ≤ s / w := by
    have : K * w ≤ s / w ^ 3 * w := mul_le_mul_of_nonneg_right hK₂ hwp.le
    refine this.trans ?_
    have e₂ : s / w ^ 3 * w = s / w ^ 2 := by field_simp
    rw [e₂]
    exact div_le_div_of_nonneg_left hsp.le hwp (le_self_pow₀ hw1 (by norm_num))
  have b₃ : q * (K * w) ≤ s / w := (mul_le_of_le_one_left (by positivity) hq₁).trans b₂
  have b₄ : 3 * (s / w) ≤ ε * s := by
    rw [mul_div_assoc', div_le_iff₀ hwp]
    have h5 : 3 ≤ ε * w := by
      have := mul_le_mul_of_nonneg_left h₂ hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
      linarith
    have := mul_le_mul_of_nonneg_right h5 hsp.le
    linarith
  linarith

/-- The lower estimates. -/
theorem lower_numbers {ε : ℝ} (hε : 0 < ε) (r : ℕ) : ∀ᶠ m : ℕ in atTop, 1 ≤ longLen m ∧
    1 ≤ √(m:ℝ) / Real.log m ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 4 * √(m:ℝ) →
      m + 2 * σ * (√(m:ℝ) / Real.log m + 1) ≤ √(m:ℝ) / Real.log m * longLen m ∧
      m + σ * (2 * (√(m:ℝ) / Real.log m + 1) + (r + 1)) ≤
        (1 + ε) * (m - 2 * r * (σ + √(m:ℝ) / Real.log m + 1)) ∧
      (longLen m : ℝ) + r + 1 ≤ m - 2 * r * (σ + √(m:ℝ) / Real.log m + 1) := by
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
  filter_upwards [log_cube_small (show (0:ℝ) < 1 / 4 by norm_num),
    log_tendsto.eventually_ge_atTop (5 + 16 / ε),
    sqrt_tendsto.eventually_ge_atTop (4 + 4 * (r + 2 + 12 * r) + 2 * (4 * (r + 3) +
      (1 + ε) * (12 * r)) / ε), eventually_ge_atTop 1] with m h₁ h₂ h₃ hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set s := √(m:ℝ) with hs
  set w := Real.log (m:ℝ) with hw
  have hs2 : (m:ℝ) = s * s := (Real.mul_self_sqrt hmR.le).symm
  have h16 : 0 < 16 / ε := by positivity
  have hw5 : 5 ≤ w := by linarith
  have hwp : 0 < w := by linarith
  have hx : 0 ≤ 2 * (4 * (r + 3) + (1 + ε) * (12 * (r:ℝ))) / ε := by positivity
  have hs1 : 1 ≤ s := by linarith
  have hsp : 0 < s := by linarith
  have hw3 : w ≤ w ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hκ₁ : 1 ≤ s / w := by rw [le_div_iff₀ hwp]; linarith
  have hκ₂ : s / w ≤ s := div_le_self hsp.le (by linarith)
  have hK₁ : s * w ^ 3 ≤ longLen m := Nat.le_ceil _
  have hK₂ : (longLen m : ℝ) ≤ s * w ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK₀ : (1:ℝ) ≤ longLen m := by
    refine le_trans ?_ hK₁
    exact one_le_mul_of_one_le_of_one_le hs1 (by linarith)
  refine ⟨by exact_mod_cast hK₀, hκ₁, fun σ hσ hσ₁ => ⟨?_, ?_, ?_⟩⟩
  · have e : s / w * (s * w ^ 3) = m * w ^ 2 := by rw [hs2]; field_simp
    have b₁ := mul_le_mul_of_nonneg_left hK₁ (by positivity : 0 ≤ s / w)
    rw [e] at b₁
    have b₂ : σ * (s / w + 1) ≤ 4 * s * (s + s) :=
      mul_le_mul hσ₁ (add_le_add hκ₂ hs1) (by positivity) (by positivity)
    have b₃ : (m:ℝ) * 25 ≤ m * w ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hmR.le
    linarith
  · have b₀ : 16 * (s / w) ≤ ε * s := by
      rw [mul_div_assoc', div_le_iff₀ hwp]
      have h5 : 16 ≤ ε * w := by
        have := mul_le_mul_of_nonneg_left h₂ hε.le
        rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
        linarith
      have := mul_le_mul_of_nonneg_right h5 hsp.le
      linarith
    have b₁ : σ * (2 * (s / w + 1) + (r + 1)) ≤ 4 * s * (2 * (s / w) + (r + 3)) :=
      (mul_le_mul_of_nonneg_right hσ₁ (by positivity)).trans (le_of_eq (by ring))
    have b₂ : 2 * (r:ℝ) * (σ + s / w + 1) ≤ 12 * r * s := by
      have : σ + s / w + 1 ≤ 6 * s := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * (r:ℝ))
      linarith
    have b₃ : 2 * (4 * (r + 3) + (1 + ε) * (12 * (r:ℝ))) ≤ ε * s := by
      rw [← div_le_iff₀' hε]
      have : (0:ℝ) ≤ 4 + 4 * (r + 2 + 12 * r) := by positivity
      linarith
    have b₄ := mul_le_mul_of_nonneg_right b₃ hsp.le
    have b₅ := mul_le_mul_of_nonneg_right b₀ hsp.le
    have b₆ := mul_le_mul_of_nonneg_left b₂ (by linarith : 0 ≤ 1 + ε)
    rw [mul_sub, hs2]
    linarith
  · have b₂ : 2 * (r:ℝ) * (σ + s / w + 1) ≤ 12 * r * s := by
      have : σ + s / w + 1 ≤ 6 * s := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * (r:ℝ))
      linarith
    have b₁ : s * w ^ 3 ≤ s * (1 / 4 * s) := mul_le_mul_of_nonneg_left h₁ hsp.le
    have b₃ : 4 * (r + 2 + 12 * (r:ℝ)) * s ≤ s * s :=
      mul_le_mul_of_nonneg_right (by linarith) hsp.le
    have b₄ : (r:ℝ) + 2 ≤ (r + 2) * s := le_mul_of_one_le_right (by positivity) hs1
    rw [hs2]
    linarith

/-- **Theorem 20.** Take a finite family of norms invariant under permutations and changes of sign,
with or without a zero last utility, and targets with maximum one. All of them may depend on `m`.
Suppose that the reciprocal total utility of a flat prefix changes by at most `δ` between the
lengths `√m / (log m)³` and `√m (log m)³`. Then the least cost over all rules is within `ε √m` of
`2 √(W m)`, where `W` is the value of the program for the family. The lower bound tests only
utilities constant on a proper prefix. -/
theorem full_norm {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m)
    (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ) (N : Λ → SymNorm m) (z : Λ → Bool) (d : Λ → ℝ),
    (∀ l, 0 < d l) → (∀ l, d l ≤ 1) → (∃ l, d l = 1) →
    (∀ l, (N l).ratio (shortLen m) ≤ (N l).ratio (longLen m) + δ) →
    (∃ f : Rule m, f.Valid ∧ cost (fun l => (N l).domain (z l)) d f ≤
      ENNReal.ofReal ((2 * √(mixValue (fun l => (N l).prefixNorm) d
        (fun l => (N l).ratio (longLen m)) m) + ε) * √m)) ∧
    ∀ f : Rule m, f.Valid →
      ENNReal.ofReal ((2 * √(mixValue (fun l => (N l).prefixNorm) d
        (fun l => (N l).ratio (longLen m)) m) - ε) * √m) ≤
          cost (fun l => (N l).flatDomain) d f := by
  -- constants
  set t := min (ε / 4) (1 / 2) with ht
  have ht₀ : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t ≤ ε / 4 := min_le_left _ _
  have ht₂ : t ≤ 1 / 2 := min_le_right _ _
  set η := min (t ^ 2 / 2) (1 / 32) with hη
  have hη₀ : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : 2 * η ≤ t ^ 2 := by linarith [min_le_left (t ^ 2 / 2) (1 / 32 : ℝ)]
  have hη₂ : η ≤ 1 / 32 := min_le_right _ _
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / η)
  have hr₀ : (0:ℝ) < r := lt_trans (by positivity) hr
  have hrη : 1 / (r:ℝ) ≤ η := by
    rw [div_le_iff₀ hr₀]
    rw [div_lt_iff₀ hη₀] at hr
    linarith
  refine ⟨t ^ 4, by positivity, ?_⟩
  filter_upwards [upper_numbers (half_pos hε), lower_numbers ht₀ r, eventually_ge_atTop 2,
    eventually_ge_atTop (r + 1)] with m hu hl hm hrm
  intro _ Λ _ _ N z d hd₀ hd₁ hd hst
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set s := √(m:ℝ) with hs
  have hsp : 0 < s := Real.sqrt_pos.mpr hmR
  have hs2 : s * s = m := Real.mul_self_sqrt hmR.le
  have hα := mixed_ratio N hd₀ hd₁ hl.1
  have hβ := mixed_ratio N hd₀ hd₁ hu.1
  set W := mixValue (fun l => (N l).prefixNorm) d (fun l => (N l).ratio (longLen m)) m with hW
  have hW₁ : 1 / 8 ≤ W := mixValue_ge hα hd hm
  have hW₂ : W ≤ 1 / 2 := hα.value_le_half m
  constructor
  · have h4 : √(t ^ 4) = t ^ 2 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hclose := mixValue_close hα hβ (by positivity) hst m
    rw [h4, ← hW] at hclose
    set q := √(W + t ^ 2) with hq
    have hq2 : q ^ 2 = W + t ^ 2 := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hq₁ : q ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hq₂ : 1 / 4 ≤ q := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
    have hq₃ : q ≤ √W + t := by
      refine (sqrt_add_le_add (by linarith) (by positivity)).trans ?_
      rw [Real.sqrt_sq ht₀.le]
    have hqp : 0 < q := by linarith
    have hM := hu.2.2 q hq₂ hq₁
    have hfin : (2 * q + ε / 2) * s ≤ (2 * √W + ε) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hsp.le
    have hMp : 0 < (2 * √W + ε) * s := by positivity
    obtain ⟨f, hf, h⟩ := exists_rule (m := m) (D := fun l => (N l).domain (z l))
      (c := fun l => (2 * √W + ε) * s / d l) (by
        intro n hn P
        obtain ⟨μ, hμ, hμs, h⟩ := norm_profile hn P N z hu.1 hβ hu.2.1
          (hclose.trans_eq hq2.symm) (mul_pos hsp hqp)
        exact lottery_of_measure hμ hMp (hμs.trans (hM.trans hfin)) hd₀ h)
    exact ⟨f, hf, (cost_le_iff hd₀ hf hMp).mpr h⟩
  · intro f hf
    refine le_cost hd₀ hf fun C _ hC => ?_
    obtain ⟨c, M, hM, hcM, hV⟩ := exists_share hα m hη₀
    set ρ : ℝ := c / M with hρ
    have hMR : (0:ℝ) < M := by exact_mod_cast hM
    have hρ₀ : ρ ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hcM) hMR.le⟩
    have hR := hα.reward hρ₀
    set V := ρ * listValue (mixReward (fun l => (N l).prefixNorm) d
        (fun l => (N l).ratio (longLen m)) ρ) r +
      (1 - ρ) * listValue (fun j => mixReward (fun l => (N l).prefixNorm) d
        (fun l => (N l).ratio (longLen m)) ρ (j + 1)) r with hVdef
    have hrN : 0 < r := by exact_mod_cast hr₀
    have hWV : W ≤ V + 2 * η := by
      have h₁ := mul_le_mul_of_nonneg_left (hR.truncate le_rfl hrN m) hρ₀.1
      have h₂ := mul_le_mul_of_nonneg_left (hR.skip.truncate le_rfl hrN (m - 1))
        (sub_nonneg.mpr hρ₀.2)
      rw [← hW] at hV
      unfold mixAt at hV
      linarith
    have hV₀ : 1 / 16 ≤ V := by linarith
    have hVp : 0 < V := by linarith
    have hsV : 1 / 4 ≤ √V := Real.le_sqrt_of_sq_le (by linarith)
    have hsVp : 0 < √V := by linarith
    have hσ : 0 < s / √V := div_pos hsp hsVp
    have hσ₁ : s / √V ≤ 4 * s := by
      rw [div_le_iff₀ hsVp]
      have := mul_le_mul_of_nonneg_left hsV hsp.le
      linarith
    obtain ⟨n₁, n₂, n₃⟩ := hl.2.2 _ hσ hσ₁
    have hσV : (s / √V) ^ 2 * V = m := by
      rw [div_pow, Real.sq_sqrt hVp.le, div_mul_cancel₀ _ hVp.ne', sq, hs2]
    have key := norm_lower N hd₀ hl.1 hα hM hcM hρ hVp hVdef hσ hσV hl.2.1 ht₀.le n₁ n₂ n₃ hf hC
    refine le_trans ?_ key
    have e₁ : s / √V * V = s * √V := by
      rw [div_mul_eq_mul_div, div_eq_iff hsVp.ne', mul_assoc, Real.mul_self_sqrt hVp.le]
    have hWs : √W ≤ √V + t := by
      refine (Real.sqrt_le_sqrt (hWV.trans (add_le_add le_rfl hη₁))).trans ?_
      refine (sqrt_add_le_add hVp.le (by positivity)).trans ?_
      rw [Real.sqrt_sq ht₀.le]
    have hV₁ : √V ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      have h₁ := mul_le_mul_of_nonneg_left (hR.value_le_half le_rfl r) hρ₀.1
      have h₂ := mul_le_mul_of_nonneg_left (hR.skip.value_le_half le_rfl r)
        (sub_nonneg.mpr hρ₀.2)
      linarith
    rw [e₁, le_div_iff₀ (by linarith)]
    have h₁ : (2 * √W - ε) * (1 + t) ≤ 2 * √V := by
      have h₂ : 2 * √W - ε ≤ 2 * √V - 2 * t := by linarith
      have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ 1 + t)
      have h₄ : (2 * √V - 2 * t) * (1 + t) ≤ 2 * √V := by
        have h₅ := mul_le_mul_of_nonneg_right hV₁ ht₀.le
        have h₆ := mul_nonneg ht₀.le ht₀.le
        linarith
      linarith
    have := mul_le_mul_of_nonneg_right h₁ hsp.le
    linarith

end Voting

#print axioms Voting.full_norm
