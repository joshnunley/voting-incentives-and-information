import SPFront

/-! # Theorems 1, 2, 3 and 11 for restricted rules

`C` is any class of rules that contains the fixed rank scores and only restricted rules, such as
the strategyproof rules, the rules that see the position matrix, or the rules that see it with all
head-to-head totals. `D` is any domain between the binary and the balanced utilities. -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- Binary utilities belong to `D`, and all nonnegative utilities in `D` are balanced. -/
def RangeLike (D : ∀ m, Domain m) : Prop :=
  ∀ m, binary m ⊆ D m ∧ ∀ u ∈ D m, (∀ a, 0 ≤ u a) → u ∈ balanced m

theorem unitRange_like : RangeLike unitRange :=
  fun _ => ⟨binary_subset_unitRange, fun _ h h₀ => unitRange_balanced h h₀⟩

theorem binary_like : RangeLike binary :=
  fun _ => ⟨subset_rfl, fun _ h h₀ => unitRange_balanced (binary_subset_unitRange h) h₀⟩

theorem balanced_like : RangeLike balanced :=
  fun _ => ⟨fun _ h => unitRange_balanced (binary_subset_unitRange h)
    fun a => (h.1 a).elim (fun h => h.ge) (fun h => h ▸ zero_le_one), fun _ h _ => h⟩

/-- A pair of fractions guaranteed in the limit by one sequence of rules, as in the paper. -/
def Attainable (C : ∀ m, Rule m → Prop) (D : ∀ m, Domain m) (η ξ : ℝ) : Prop :=
  ∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid ∧ C m (f m)) ∧
    ENNReal.ofReal η ≤ liminf (fun m : ℕ =>
      ENNReal.ofReal √(m * Real.log m) / distortion (f m) (unitSum m)) atTop ∧
    ENNReal.ofReal ξ ≤ liminf (fun m : ℕ =>
      ENNReal.ofReal ((m:ℝ) ^ (2 / 3 : ℝ)) / distortion (f m) (D m)) atTop

/-- A lower limit of ratios as a family of eventual bounds. -/
theorem le_liminf_ratio {s : ℕ → ℝ} {d : ℕ → ℝ≥0∞} (hs : ∀ᶠ m in atTop, 0 < s m) {x : ℝ}
    (hx : 0 < x) : ENNReal.ofReal x ≤ liminf (fun m => ENNReal.ofReal (s m) / d m) atTop ↔
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop, d m ≤ ENNReal.ofReal (s m / (θ * x)) := by
  rw [le_liminf_iff]
  constructor
  · intro h θ hθ hθ₁
    have hθx : 0 < θ * x := by positivity
    filter_upwards [h _ ((ENNReal.ofReal_lt_ofReal_iff hx).mpr (by nlinarith : θ * x < x))]
      with m hm
    rw [ENNReal.ofReal_div_of_pos hθx, ENNReal.le_div_iff_mul_le
      (Or.inl (by simpa using hθx)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact ENNReal.mul_le_of_le_div hm.le
  · intro h y hy
    obtain ⟨r, hr, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
    have hrx : r < x := (ENNReal.ofReal_lt_ofReal_iff hx).mp h₂
    have hr₀ : 0 < r := by
      rcases hr.eq_or_lt with rfl | h₀
      · simp at h₁
      · exact h₀
    filter_upwards [h (r / x) (by positivity) ((div_lt_one hx).mpr hrx), hs] with m hm hsm
    refine h₁.trans_le ?_
    rw [div_mul_cancel₀ _ hx.ne'] at hm
    rw [ENNReal.le_div_iff_mul_le (Or.inr (by simpa using hsm)) (Or.inr ENNReal.ofReal_ne_top)]
    calc ENNReal.ofReal r * d m ≤ ENNReal.ofReal r * ENNReal.ofReal (s m / r) := by gcongr
      _ = ENNReal.ofReal (s m) := by rw [← ENNReal.ofReal_mul hr₀.le, mul_div_cancel₀ _ hr₀.ne']

theorem region_iff {η ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∃ B H A : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ 0 ≤ A ∧ B + H + A = 1 ∧ η ^ 2 ≤ 8 * B * H ∧
      ξ ^ 3 ≤ 12 * B ^ 2 * A) ↔
    ∃ B, 0 < B ∧ B + η ^ 2 / (8 * B) + ξ ^ 3 / (12 * B ^ 2) ≤ 1 := by
  constructor
  · rintro ⟨B, H, A, hB, _, _, hsum, h₁, h₂⟩
    rcases hB.eq_or_lt with rfl | hB
    · have h₃ : η = 0 := by
        have : η ^ 2 ≤ 0 := by simpa using h₁
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (by positivity))
      have h₄ : ξ = 0 := by
        have : ξ ^ 3 ≤ 0 := by simpa using h₂
        exact pow_eq_zero_iff (three_ne_zero) |>.mp (le_antisymm this (by positivity))
      exact ⟨1, one_pos, by rw [h₃, h₄]; norm_num⟩
    · refine ⟨B, hB, ?_⟩
      have h₃ : η ^ 2 / (8 * B) ≤ H := by rw [div_le_iff₀ (by positivity)]; linarith
      have h₄ : ξ ^ 3 / (12 * B ^ 2) ≤ A := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  · rintro ⟨B, hB, h⟩
    have h₂ : 0 ≤ ξ ^ 3 / (12 * B ^ 2) := by positivity
    refine ⟨B, η ^ 2 / (8 * B), 1 - B - η ^ 2 / (8 * B), hB.le, by positivity, by linarith,
      by ring, le_of_eq (by field_simp), ?_⟩
    have h₃ : ξ ^ 3 / (12 * B ^ 2) ≤ 1 - B - η ^ 2 / (8 * B) := by linarith
    rw [div_le_iff₀ (by positivity)] at h₃
    linarith

/-- The bounds that a sequence of rules needs, with room `θ`. -/
theorem front_bounds {C : ∀ m, Rule m → Prop} (hC : Between C) {D : ∀ m, Domain m}
    (hD : RangeLike D) {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    (∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid ∧ C m (f m)) ∧
      (0 < η → ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop,
        distortion (f m) (unitSum m) ≤ ENNReal.ofReal (endScale true m / (θ * η))) ∧
      (0 < ξ → ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop,
        distortion (f m) (D m) ≤ ENNReal.ofReal (endScale false m / (θ * ξ)))) ↔
    ∃ B, 0 < B ∧ B + η ^ 2 / (8 * B) + ξ ^ 3 / (12 * B ^ 2) ≤ 1 := by
  constructor
  · rintro ⟨f, hf, h₁, h₂⟩
    refine front_necessity (c := fun l => if l then η else ξ) (f := f)
      (fun l => by cases l <;> simpa) ?_ fun l hl θ hθ hθ₁ => ?_
    · filter_upwards [eventually_gt_atTop 0] with m hm
      exact ⟨(hf m hm).1, (hC m _).2 (hf m hm).2⟩
    · cases l
      · filter_upwards [h₂ (by simpa using hl) θ hθ hθ₁] with m hm
        exact (distortion_mono (range_flat.trans (hD m).1)).trans hm
      · filter_upwards [h₁ (by simpa using hl) θ hθ hθ₁, eventually_gt_atTop 0] with m hm hm₀
        have : NeZero m := ⟨hm₀.ne'⟩
        exact (distortion_mono sum_flat).trans hm
  · rintro ⟨B, hB, h⟩
    obtain ⟨f, hf, h₁⟩ := front_sufficiency hη hξ hB h
    refine ⟨f, fun m hm => ⟨(hf m hm).1, (hC m _).1 (hf m hm).2⟩, fun hp θ hθ hθ₁ => ?_,
      fun hp θ hθ hθ₁ => ?_⟩
    · exact (h₁ θ hθ hθ₁).mono fun m hm => hm.1 hp
    · exact (h₁ θ hθ hθ₁).mono fun m hm => hm.2 hp (D m) (hD m).2

/-- **Theorem 12 (strategyproof frontier), for every class of restricted rules.** -/
theorem restricted_frontier {C : ∀ m, Rule m → Prop} (hC : Between C) {D : ∀ m, Domain m}
    (hD : RangeLike D) {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    Attainable C D η ξ ↔ ∃ B H A : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ 0 ≤ A ∧ B + H + A = 1 ∧
      η ^ 2 ≤ 8 * B * H ∧ ξ ^ 3 ≤ 12 * B ^ 2 * A := by
  rw [region_iff hξ, ← front_bounds hC hD hη hξ]
  have hs : ∀ l, ∀ᶠ m in atTop, 0 < endScale l m := fun l => by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact endScale_pos l hm
  have key : ∀ (l : Bool) (x : ℝ) (d : ℕ → ℝ≥0∞), 0 ≤ x →
      (ENNReal.ofReal x ≤ liminf (fun m => ENNReal.ofReal (endScale l m) / d m) atTop ↔
        (0 < x → ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop,
          d m ≤ ENNReal.ofReal (endScale l m / (θ * x)))) := by
    intro l x d hx
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [le_liminf_ratio (hs l) hx]
      exact ⟨fun h _ => h, fun h => h hx⟩
  refine exists_congr fun f => and_congr_right fun _ => and_congr ?_ ?_
  · exact key true η _ hη
  · exact key false ξ _ hξ

/-- **Theorem 2, strategyproof rules.** Relaxations `s` and `r` of the two best constants are
possible together exactly when some split `B` satisfies the inequality (4) of the paper. -/
theorem restricted_pair {C : ∀ m, Rule m → Prop} (hC : Between C) {D : ∀ m, Domain m}
    (hD : RangeLike D) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid ∧ C m (f m)) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop,
        distortion (f m) (unitSum m) ≤ ENNReal.ofReal ((s + ε) * √(m * Real.log m / 2)) ∧
        distortion (f m) (D m) ≤
          ENNReal.ofReal ((r + ε) * ((9 / 16 : ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (2 / 3 : ℝ)))) ↔
    ∃ B, 0 < B ∧ B < 1 ∧ B + 1 / (4 * B * s ^ 2) + 4 / (27 * B ^ 2 * r ^ 3) ≤ 1 := by
  set k := (9 / 16 : ℝ) ^ (1 / 3 : ℝ) with hk
  have hk₀ : 0 < k := by positivity
  have hk₃ : k ^ 3 = 9 / 16 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2₀ : 0 < √(2:ℝ) := by positivity
  have hη : 0 < √2 / s := by positivity
  have hξ : 0 < 1 / (k * r) := by positivity
  have hterm : ∀ B : ℝ, 0 < B → B + (√2 / s) ^ 2 / (8 * B) + (1 / (k * r)) ^ 3 / (12 * B ^ 2) =
      B + 1 / (4 * B * s ^ 2) + 4 / (27 * B ^ 2 * r ^ 3) := by
    intro B hB
    have h₁ : (√2 / s) ^ 2 = 2 / s ^ 2 := by rw [div_pow, sq, h2]
    have h₂ : (1 / (k * r)) ^ 3 = 16 / (9 * r ^ 3) := by
      rw [div_pow, mul_pow, hk₃]; field_simp
    rw [h₁, h₂]
    field_simp
    ring
  have hregion : (∃ B, 0 < B ∧ B + (√2 / s) ^ 2 / (8 * B) + (1 / (k * r)) ^ 3 / (12 * B ^ 2) ≤ 1) ↔
      ∃ B, 0 < B ∧ B < 1 ∧ B + 1 / (4 * B * s ^ 2) + 4 / (27 * B ^ 2 * r ^ 3) ≤ 1 := by
    constructor
    · rintro ⟨B, hB, h⟩
      rw [hterm B hB] at h
      refine ⟨B, hB, ?_, h⟩
      have h₁ : 0 < 1 / (4 * B * s ^ 2) := by positivity
      have h₂ : 0 < 4 / (27 * B ^ 2 * r ^ 3) := by positivity
      linarith
    · rintro ⟨B, hB, _, h⟩
      exact ⟨B, hB, by rwa [hterm B hB]⟩
  rw [← hregion, ← front_bounds hC hD hη.le hξ.le]
  -- translate relative room into additive room
  have trans : ∀ (g : ℕ → ℝ) (x : ℝ) (d : ℕ → ℝ≥0∞), (∀ m, 0 ≤ g m) → 0 < x →
      ((∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, d m ≤ ENNReal.ofReal ((x + ε) * g m)) ↔
        ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ m in atTop, d m ≤ ENNReal.ofReal (x / θ * g m)) := by
    intro g x d hg hx
    constructor
    · intro h θ hθ hθ₁
      have : x < x / θ := by rw [lt_div_iff₀ hθ]; nlinarith
      filter_upwards [h (x / θ - x) (by linarith)] with m hm
      rwa [add_sub_cancel] at hm
    · intro h ε hε
      filter_upwards [h (x / (x + ε)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)]
        with m hm
      rwa [div_div_cancel₀ hx.ne'] at hm
  refine exists_congr fun f => and_congr_right fun _ => ?_
  have e₁ : ∀ (m : ℕ) (θ : ℝ), 0 < θ →
      s / θ * √(m * Real.log m / 2) = endScale true m / (θ * (√2 / s)) := by
    intro m θ hθ
    rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg m))]
    simp only [endScale, if_true]
    field_simp
  have e₂ : ∀ (m : ℕ) (θ : ℝ), 0 < θ →
      r / θ * (k * (m:ℝ) ^ (2 / 3 : ℝ)) = endScale false m / (θ * (1 / (k * r))) := by
    intro m θ hθ
    simp only [endScale, Bool.false_eq_true, if_false]
    field_simp
  constructor
  · intro h
    refine ⟨fun _ θ hθ hθ₁ => ?_, fun _ θ hθ hθ₁ => ?_⟩
    · have := (trans (fun m => √(m * Real.log m / 2)) s _ (fun m => Real.sqrt_nonneg _) hs).mp
        (fun ε hε => (h ε hε).mono fun m hm => hm.1) θ hθ hθ₁
      exact this.mono fun m hm => by rwa [e₁ m θ hθ] at hm
    · have := (trans (fun m => k * (m:ℝ) ^ (2 / 3 : ℝ)) r _ (fun m => by positivity) hr).mp
        (fun ε hε => (h ε hε).mono fun m hm => hm.2) θ hθ hθ₁
      exact this.mono fun m hm => by rwa [e₂ m θ hθ] at hm
  · rintro ⟨h₁, h₂⟩ ε hε
    refine ((trans (fun m => √(m * Real.log m / 2)) s _ (fun m => Real.sqrt_nonneg _) hs).mpr
      (fun θ hθ hθ₁ => ?_) ε hε).and
      ((trans (fun m => k * (m:ℝ) ^ (2 / 3 : ℝ)) r _ (fun m => by positivity) hr).mpr
        (fun θ hθ hθ₁ => ?_) ε hε)
    · exact (h₁ hη θ hθ hθ₁).mono fun m hm => by rwa [e₁ m θ hθ]
    · exact (h₂ hξ θ hθ hθ₁).mono fun m hm => by rwa [e₂ m θ hθ]

/-- The condition (4) with one common relaxation. -/
def Common (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ B, 0 < B ∧ B < 1 ∧ B + 1 / (4 * B * ρ ^ 2) + 4 / (27 * B ^ 2 * ρ ^ 3) ≤ 1

/-- **The best common relaxation.** The possible common relaxations form a closed half-line that
starts at `1.3438342…`. -/
theorem common_relaxation : ∃ ρ₀ : ℝ, 1.3438342 < ρ₀ ∧ ρ₀ < 1.3438343 ∧
    ∀ ρ : ℝ, Common ρ ↔ ρ₀ ≤ ρ := by
  have hup : ∀ ρ ρ', Common ρ → ρ ≤ ρ' → Common ρ' := by
    rintro ρ ρ' ⟨hρ, B, hB, hB₁, h⟩ hle
    refine ⟨hρ.trans_le hle, B, hB, hB₁, le_trans ?_ h⟩
    gcongr
  have hin : Common 1.34383425 := by
    refine ⟨by norm_num, 0.58821727, by norm_num, by norm_num, by norm_num⟩
  have hout : ¬ Common 1.3438342005 := by
    rintro ⟨_, B, hB, hB₁, h⟩
    have h₁ : B ^ 3 - B ^ 2 + B / (4 * 1.3438342005 ^ 2) + 4 / (27 * 1.3438342005 ^ 3) ≤ 0 := by
      have h₂ := mul_le_mul_of_nonneg_right h (sq_nonneg B)
      have e : (B + 1 / (4 * B * 1.3438342005 ^ 2) + 4 / (27 * B ^ 2 * 1.3438342005 ^ 3)) * B ^ 2 =
          B ^ 3 + B / (4 * 1.3438342005 ^ 2) + 4 / (27 * 1.3438342005 ^ 3) := by
        field_simp
      rw [e] at h₂
      linarith
    have h₃ : 0 ≤ (B - 0.588217271) ^ 2 * (B + 2 * 0.588217271 - 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    norm_num at h₁
    nlinarith
  set S := {ρ | Common ρ} with hS
  have hne : S.Nonempty := ⟨_, hin⟩
  have hbdd : BddBelow S := ⟨1.3438342005, fun ρ hρ => by
    by_contra hlt
    exact hout (hup _ _ hρ (not_le.mp hlt).le)⟩
  have hlow : 1.3438342005 ≤ sInf S := le_csInf hne fun ρ hρ => by
    by_contra hlt
    exact hout (hup _ _ hρ (not_le.mp hlt).le)
  have hpos : 0 < sInf S := lt_of_lt_of_le (by norm_num) hlow
  have hmem : Common (sInf S) := by
    set ρ₀ := sInf S
    have hc : ∀ l, 0 < (fun l : Bool => if l then √2 / ρ₀ else (16 / 9 : ℝ) ^ (1 / 3 : ℝ) / ρ₀) l :=
      fun l => by cases l <;> simp <;> positivity
    have hcube : ((16 / 9 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 16 / 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    have hval : ∀ θ B : ℝ, B + ∑ l, powerTerm (endExp l)
        (θ * (fun l : Bool => if l then √2 / ρ₀ else (16 / 9 : ℝ) ^ (1 / 3 : ℝ) / ρ₀) l) B =
          B + (θ * √2 / ρ₀) ^ 2 / (8 * B) +
            (θ * (16 / 9 : ℝ) ^ (1 / 3 : ℝ) / ρ₀) ^ 3 / (12 * B ^ 2) := by
      intro θ B
      rw [Fintype.sum_bool]
      simp only [powerTerm, endExp, Bool.false_eq_true, if_false, if_true, zero_ne_one, sub_zero]
      have h₃ : ∀ x : ℝ, x ^ (3:ℝ) = x ^ 3 := fun x => by exact_mod_cast Real.rpow_natCast x 3
      rw [h₃, Real.rpow_two B, mul_div_assoc, mul_div_assoc]
      ring
    obtain ⟨B, hB, h⟩ := powerLimit_closed (β := endExp) (fun l => (endExp_bounds l).1)
      (fun l => (endExp_bounds l).2) hc fun θ hθ hθ₁ => by
        have hlt : ρ₀ < ρ₀ / θ := by rw [lt_div_iff₀ hθ]; nlinarith
        obtain ⟨ρ, hρ, hρlt⟩ := exists_lt_of_csInf_lt hne hlt
        obtain ⟨_, B, hB, _, h⟩ := hup _ _ hρ hρlt.le
        refine (powerLimit_le (fun l => (endExp_bounds l).2) (fun l => mul_pos hθ (hc l)) hB).trans ?_
        rw [hval]
        refine le_trans (le_of_eq ?_) h
        rw [div_pow, mul_pow, h2, div_pow, mul_pow, hcube]
        field_simp
        ring
    have hv := hval 1 B
    simp only [one_mul] at hv
    rw [hv, div_pow, h2, div_pow, hcube] at h
    have h₁ : 0 < 2 / ρ₀ ^ 2 / (8 * B) := by positivity
    have h₂ : 0 < 16 / 9 / ρ₀ ^ 3 / (12 * B ^ 2) := by positivity
    refine ⟨hpos, B, hB, by linarith, le_trans (le_of_eq ?_) h⟩
    field_simp
    ring
  refine ⟨sInf S, lt_of_lt_of_le (by norm_num) hlow, lt_of_le_of_lt (csInf_le hbdd hin)
    (by norm_num), fun ρ => ⟨fun h => csInf_le hbdd h, fun h => hup _ _ hmem h⟩⟩

end Voting

#print axioms Voting.restricted_frontier
#print axioms Voting.restricted_pair
#print axioms Voting.common_relaxation
