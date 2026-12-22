import Explicit

/-! # Computing the optimal three-candidate rule on a grid

The fixed point of the appendix can be computed with each infimum restricted to grid points. The
restricted operator is again a contraction with factor `.93`. At the exact fixed point the
restriction costs at most `60 Δ` for points at distance `Δ`, so after convergence the weighted error
is at most `60 Δ / (.24 * .07)`. A value close to zero at the origin locates the optimal parameter. -/

noncomputable section
open Filter Topology

namespace Three.Bellman
variable {e x r M Δ : ℝ} {H G : ℝ → ℝ} {S : Set ℝ} {a : Choice}

/-- A grid contains the ends of the intervals of the operator, and consecutive points are at most
`Δ` apart. -/
structure Grid (S : Set ℝ) (Δ : ℝ) : Prop where
  ends : (0:ℝ) ∈ S ∧ (0.18:ℝ) ∈ S ∧ (0.65:ℝ) ∈ S ∧ (0.8:ℝ) ∈ S ∧ (1.1:ℝ) ∈ S
  near : ∀ y, Domain y → ∃ s ∈ S, s ≤ y ∧ y ≤ s + Δ

/-- The multiples of `1 / N` form a grid when `N` is a multiple of `100`. -/
theorem uniform_grid {N : ℕ} (hN : 0 < N) (h : 100 ∣ N) :
    Grid {x : ℝ | ∃ k : ℕ, x = k / N} (1 / N) := by
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨d, rfl⟩ := h
  have hd : (d:ℝ) ≠ 0 := by rintro h; rw [Nat.cast_eq_zero] at h; subst h; simp at hN
  refine ⟨⟨⟨0, by simp⟩, ⟨18 * d, ?_⟩, ⟨65 * d, ?_⟩, ⟨80 * d, ?_⟩, ⟨110 * d, ?_⟩⟩, fun y hy => ?_⟩
  · push_cast; field_simp; norm_num
  · push_cast; field_simp; norm_num
  · push_cast; field_simp; norm_num
  · push_cast; field_simp; norm_num
  · refine ⟨(⌊y * ((100 * d : ℕ) : ℝ)⌋₊ : ℝ) / ((100 * d : ℕ) : ℝ), ⟨_, rfl⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hNr]
      exact Nat.floor_le (mul_nonneg hy.1 hNr.le)
    · rw [← add_div, le_div_iff₀ hNr]
      exact (Nat.lt_floor_add_one _).le

theorem Grid.pick (h : Grid S Δ) {b t y : ℝ} (hb : b ∈ S) (h₀ : 0 ≤ b) (ht : t ≤ 1.1)
    (hy : Band b t y) : ∃ s ∈ S, Band b t s ∧ |s - y| ≤ Δ := by
  obtain ⟨s, hs, h₁, h₂⟩ := h.near y ⟨h₀.trans hy.1, hy.2.trans ht⟩
  rcases le_total b s with h₃ | h₃
  · exact ⟨s, hs, ⟨h₃, h₁.trans hy.2⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨b, hb, ⟨le_rfl, hy.1.trans hy.2⟩, abs_le.mpr ⟨by linarith, by linarith [hy.1]⟩⟩

/-- The choices with all coordinates on the grid. -/
def On (S : Set ℝ) : Choice → Prop
  | .D y => y ∈ S
  | .J v l => v ∈ S ∧ l ∈ S

/-- The operator with each infimum restricted to the grid. -/
def gridUpdate (S : Set ℝ) (e : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ a : Choice, valid x a ∧ On S a ∧ fee e H x a = t}

theorem Grid.nonempty (h : Grid S Δ) (e : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    {t : ℝ | ∃ a : Choice, valid x a ∧ On S a ∧ fee e H x a = t}.Nonempty :=
  ⟨_, .D 0.8, ⟨le_rfl, by norm_num⟩, h.ends.2.2.2.1, rfl⟩

theorem grid_upper (hh : Limited H) (hx : Domain x) (ha : valid x a) (hs : On S a) :
    gridUpdate S e H x ≤ fee e H x a :=
  csInf_le ((hh.below e hx).mono (by rintro _ ⟨b, hb, _, h⟩; exact ⟨b, hb, h⟩)) ⟨a, ha, hs, rfl⟩

theorem Grid.lower (h : Grid S Δ) (hh : Limited H) (hx : Domain x) :
    update e H x ≤ gridUpdate S e H x := by
  refine le_csInf (h.nonempty e H x) ?_
  rintro _ ⟨a, ha, -, rfl⟩
  exact hh.upper e hx ha

/-- The operator restricted to the grid is again a contraction with factor `.93`. -/
theorem Grid.contract (h : Grid S Δ) (hh : Limited H) (hg : Limited G) (hm : 0 ≤ M)
    (hn : Near H G M) : Near (gridUpdate S e H) (gridUpdate S e G) (0.93 * M) := by
  have key : ∀ F K : ℝ → ℝ, Limited F → Limited K → Near F K M → ∀ x, Domain x →
      gridUpdate S e F x - 0.93 * (weight x * M) ≤ gridUpdate S e K x := by
    intro F K hF _ hFK x hx
    refine le_csInf (h.nonempty e K x) ?_
    rintro _ ⟨a, ha, hs, rfl⟩
    have h₁ := grid_upper (e := e) hF hx ha hs
    have h₂ := (abs_le.mp (fee_diff e hx ha hm hFK)).2
    linarith
  intro x hx
  have h₁ := key H G hh hg hn x hx
  have h₂ := key G H hg hh (fun y hy => by rw [abs_sub_comm]; exact hn y hy) x hx
  rw [abs_le]
  constructor <;> linarith

/-! ### The loss at the exact fixed point -/

/-- The facts used about the fixed point: it is nondecreasing with slope at most four, and its values
lie between `-.01` and `2`. -/
structure Tame (H : ℝ → ℝ) : Prop where
  rate : rate H 0 1.1 0 4
  low : ∀ x, Domain x → -0.01 ≤ H x
  high : ∀ x, Domain x → H x ≤ 2

theorem Tame.lip (h : Tame H) {y z : ℝ} (hy : Domain y) (hz : Domain z) :
    |H y - H z| ≤ 4 * |y - z| := by
  rcases le_total z y with hyz | hyz
  · have := h.rate z y hz hy hyz
    rw [abs_of_nonneg (by linarith [this.1] : 0 ≤ H y - H z), abs_of_nonneg (sub_nonneg.mpr hyz)]
    exact this.2
  · have := h.rate y z hy hz hyz
    rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (by linarith [this.1] : 0 ≤ H z - H y),
      abs_of_nonneg (sub_nonneg.mpr hyz)]
    exact this.2

theorem linear_bound {p s q t A B Δ : ℝ} (hs : |s| ≤ A) (hp : |p| ≤ Δ) (ht : |t| ≤ B)
    (hq : |q| ≤ 4 * Δ) : |p * s + t * q| ≤ (A + 4 * B) * Δ := by
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans hp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hp hs (abs_nonneg _) hΔ
  have h₂ := mul_le_mul ht hq (abs_nonneg _) ((abs_nonneg _).trans ht)
  linarith

theorem tiny {e s : ℝ} (he : |e| ≤ 0.001) (hs : |s| ≤ 4) : |e * s| ≤ 0.004 := by
  rw [abs_mul]
  exact (mul_le_mul he hs (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Moving the coordinate of `D`. -/
theorem Tame.moveD (h : Tame H) (he : |e| ≤ 0.001) (hx : Domain x) {y z : ℝ}
    (hy : Band 0.8 1.1 y) (hz : Band 0.8 1.1 z) :
    |fee e H x (.D y) - fee e H x (.D z)| ≤ 30 * |y - z| := by
  have hd : 0 < 4 - x := by linarith [hx.2]
  have dy : Domain y := ⟨by linarith [hy.1], hy.2⟩
  have dz : Domain z := ⟨by linarith [hz.1], hz.2⟩
  have h₁ := h.low y dy
  have h₂ := h.high y dy
  have h₃ := abs_le.mp (tiny he (s := x / 8 - 2 / 3 + (y + z) / 4)
    (abs_le.mpr ⟨by linarith [hx.1, hy.1, hz.1], by linarith [hx.2, hy.2, hz.2]⟩))
  rw [fee, fee, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have e₁ : K e (-x) y y + (4 * y + x - 4) * H y - (K e (-x) z z + (4 * z + x - 4) * H z) =
      (y - z) * (-9 + y + z + x / 2 + 4 * H y + e * (x / 8 - 2 / 3 + (y + z) / 4)) +
        (4 * z + x - 4) * (H y - H z) := by unfold K E; ring
  rw [e₁]
  refine (linear_bound (A := 8) (B := 1.5) (abs_le.mpr ⟨?_, ?_⟩) le_rfl
    (abs_le.mpr ⟨?_, ?_⟩) (h.lip dy dz)).trans ?_
  · linarith [hx.1, hy.1, hz.1, h₃.1]
  · linarith [hx.2, hy.2, hz.2, h₃.2]
  · linarith [hx.1, hz.1]
  · linarith [hx.2, hz.2]
  · nlinarith [abs_nonneg (y - z), hx.2]

/-- Moving the second coordinate of `J`. -/
theorem Tame.moveL (h : Tame H) (he : |e| ≤ 0.001) (hx : Domain x) {v y z : ℝ}
    (hv : Band 0 0.18 v) (hy : Band 0.65 0.8 y) (hz : Band 0.65 0.8 z) :
    |fee e H x (.J v y) - fee e H x (.J v z)| ≤ 30 * |y - z| := by
  have hd : 0 < 4 + v - 2 * x := by linarith [hx.2, hv.1]
  have dy : Domain y := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have dz : Domain z := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have dv : Domain v := ⟨hv.1, by linarith [hv.2]⟩
  have h₁ := h.low y dy
  have h₂ := h.high y dy
  have h₄ := h.low v dv
  have h₅ := h.high v dv
  have h₃ := abs_le.mp (tiny he (s := v / 8 + 1 / 3)
    (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩))
  rw [fee, fee, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have e₁ : K e v y x + (4 + y - x + v) * H v + (y + x) * H y -
      (K e v z x + (4 + z - x + v) * H v + (z + x) * H z) =
      (y - z) * (-5 + v / 2 + H v + H y + e * (v / 8 + 1 / 3)) + (z + x) * (H y - H z) := by
    unfold K E; ring
  rw [e₁]
  refine (linear_bound (A := 6) (B := 1.9) (abs_le.mpr ⟨?_, ?_⟩) le_rfl
    (abs_le.mpr ⟨?_, ?_⟩) (h.lip dy dz)).trans ?_
  · linarith [hv.1, h₃.1]
  · linarith [hv.2, h₃.2]
  · linarith [hx.1, hz.1]
  · linarith [hx.2, hz.2]
  · nlinarith [abs_nonneg (y - z), hx.2, hv.1]

/-- The values of `J` in the last case. -/
theorem Tame.sizeJ (h : Tame H) (he : |e| ≤ 0.001) (hx : Domain x) (hx' : 0.84 ≤ x) {v l : ℝ}
    (hv : Band 0 0.18 v) (hl : Band 0.65 0.8 l) : |fee e H x (.J v l)| ≤ 10 := by
  have hd : 1.8 ≤ 4 + v - 2 * x := by linarith [hx.2, hv.1]
  have dl : Domain l := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have dv : Domain v := ⟨hv.1, by linarith [hv.2]⟩
  have hv₁ := h.low v dv
  have hv₂ : H v ≤ 2 := h.high v dv
  have h₁ := h.low l dl
  have h₂ := h.high l dl
  have h₃ := abs_le.mp (tiny he (diaJ hx hv hl))
  have h₄ : |(4 + l - x + v) * H v| ≤ 4.14 * 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [hx.2, hl.1, hv.1], by linarith [hl.2, hv.2]⟩)
      (abs_le.mpr ⟨by linarith, hv₂⟩) (abs_nonneg _) (by norm_num)
  have h₅ : |(l + x) * H l| ≤ 1.9 * 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [hx.1, hl.1], by linarith [hx.2, hl.2]⟩)
      (abs_le.mpr ⟨by linarith, h₂⟩) (abs_nonneg _) (by norm_num)
  have h₆ := abs_le.mp h₄
  have h₇ := abs_le.mp h₅
  rw [fee, abs_div, abs_of_pos (by linarith : 0 < 4 + v - 2 * x),
    div_le_iff₀ (by linarith : 0 < 4 + v - 2 * x), abs_le]
  have hvv : v ^ 2 ≤ 0.04 := by nlinarith [hv.1, hv.2]
  have hxx : x ^ 2 ≤ 1.21 := by nlinarith [hx.1, hx.2]
  have hxv : x * v ≤ 0.2 := by nlinarith [hx.1, hx.2, hv.1, hv.2]
  have hlv : l * v ≤ 0.15 := by nlinarith [hl.1, hl.2, hv.1, hv.2]
  have hxv₀ : 0 ≤ x * v := mul_nonneg hx.1 hv.1
  have hlv₀ : 0 ≤ l * v := mul_nonneg dl.1 hv.1
  unfold K
  constructor <;>
    linarith [h₃.1, h₃.2, h₆.1, h₆.2, h₇.1, h₇.2, hv.1, hv.2, hl.1, hl.2, hx.1, hx.2, sq_nonneg v,
      sq_nonneg x]

/-- Moving the first coordinate of `J`. -/
theorem Tame.moveV (h : Tame H) (he : |e| ≤ 0.001) (hx : Domain x) (hx' : 0.84 ≤ x) {l y z : ℝ}
    (hl : Band 0.65 0.8 l) (hy : Band 0 0.18 y) (hz : Band 0 0.18 z) :
    |fee e H x (.J y l) - fee e H x (.J z l)| ≤ 30 * |y - z| := by
  have hd : 1.8 ≤ 4 + y - 2 * x := by linarith [hx.2, hy.1]
  have hd' : 0 < 4 + z - 2 * x := by linarith [hx.2, hz.1]
  have dy : Domain y := ⟨hy.1, by linarith [hy.2]⟩
  have dz : Domain z := ⟨hz.1, by linarith [hz.2]⟩
  have h₁ := h.low y dy
  have h₂ := h.high y dy
  have h₃ := abs_le.mp (tiny he (s := l / 8 - x / 4 + (y + z) / 8 + 5 / 6)
    (abs_le.mpr ⟨by linarith [hy.1, hz.1, hl.1, hx.2], by linarith [hy.2, hz.2, hl.2, hx.1]⟩))
  have h₄ := abs_le.mp (h.sizeJ he hx hx' hz hl)
  set F := fee e H x (.J z l) with hF
  have eF : F * (4 + z - 2 * x) = K e z l x + (4 + l - x + z) * H z + (l + x) * H l := by
    rw [hF, fee, div_mul_cancel₀ _ hd'.ne']
  have e₂ : fee e H x (.J y l) - F = ((y - z) * (-3 + (y + z) / 2 - x + l / 2 + H y - F +
      e * (l / 8 - x / 4 + (y + z) / 8 + 5 / 6)) + (4 + l - x + z) * (H y - H z)) /
        (4 + y - 2 * x) := by
    rw [eq_div_iff (by linarith : (4 + y - 2 * x) ≠ 0), sub_mul, fee,
      div_mul_cancel₀ _ (by linarith : (4 + y - 2 * x) ≠ 0)]
    have : F * (4 + y - 2 * x) = F * (4 + z - 2 * x) + F * (y - z) := by ring
    rw [this, eF]
    unfold K E; ring
  rw [e₂, abs_div, abs_of_pos (by linarith : 0 < 4 + y - 2 * x), div_le_iff₀ (by linarith)]
  refine (linear_bound (A := 14.5) (B := 4.14) (abs_le.mpr ⟨?_, ?_⟩) le_rfl
    (abs_le.mpr ⟨?_, ?_⟩) (h.lip dy dz)).trans ?_
  · linarith [hy.1, hz.1, hl.1, hx.2, h₃.1, h₄.2]
  · linarith [hy.2, hz.2, hl.2, hx.1, h₃.2, h₄.1]
  · linarith [hx.2, hz.1, hl.1]
  · linarith [hz.2, hl.2]
  · nlinarith [abs_nonneg (y - z)]

/-- **The loss of the grid.** At a function with these properties the restriction to a grid raises the
minimum by at most `60 Δ`. -/
theorem Grid.loss (h : Grid S Δ) (hH : Tame H) (he : |e| ≤ 0.001) (hx : Domain x) :
    gridUpdate S e H x ≤ update e H x + 60 * Δ := by
  have hh : Limited H := ⟨10, by norm_num, fun x hx => by
    have h₁ := hH.low x hx
    have h₂ := hH.high x hx
    have h₃ := (weight_bounds x).1
    rw [Pi.zero_apply, sub_zero, abs_le]
    constructor <;> linarith⟩
  rw [← sub_le_iff_le_add]
  refine le_csInf (Bellman.available e H x) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [sub_le_iff_le_add]
  have hΔ : 0 ≤ Δ := by
    obtain ⟨s, -, h₁, h₂⟩ := h.near 0 at_zero
    linarith
  cases a with
  | D y =>
    have hy : Band 0.8 1.1 y := ha
    obtain ⟨s, hs, hb, hd⟩ := h.pick h.ends.2.2.2.1 (by norm_num) le_rfl hy
    have h₁ := grid_upper (S := S) (e := e) (a := .D s) hh hx hb hs
    have h₂ := (abs_le.mp (hH.moveD he hx hb hy)).2
    linarith
  | J v l =>
    obtain ⟨hx', hv, hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    obtain ⟨s, hs, hb, hd⟩ := h.pick h.ends.1 le_rfl (by norm_num) hv
    obtain ⟨t, ht, hc, hd'⟩ := h.pick h.ends.2.2.1 (by norm_num) (by norm_num) hl
    have h₁ := grid_upper (S := S) (e := e) (a := .J s t) hh hx ⟨hx', hb, hc⟩ ⟨hs, ht⟩
    have h₂ := (abs_le.mp (hH.moveV he hx hx' hc hb hv)).2
    have h₃ := (abs_le.mp (hH.moveL he hx hv hc hl)).2
    linarith

theorem solution_tame (he : insideRange e) : Tame (solution e) := by
  have hc : ∀ x, Domain x → Band (-0.01) 2 (solution e x) := fun x hx => by
    have h₁ := abs_le.mp (Cert.guide.close he hx)
    have h₂ := Cert.P_range hx
    have h₃ := h₂.1
    have h₄ := h₂.2
    norm_num at h₁ h₃ h₄
    constructor <;> norm_num <;> linarith [h₁.1, h₁.2]
  exact ⟨Cert.tests.full.rates Cert.guide he, fun x hx => (hc x hx).1, fun x hx => (hc x hx).2⟩

theorem solution_limited (e : ℝ) : Limited (solution e) := limited _

/-- **The error after grid iteration.** If one more step of the grid iteration changes `H` by at most
`r` in the weighted norm, then `H` is within `(60 Δ / .24 + r) / .07` of the exact fixed point. After
convergence `r = 0`. -/
theorem Grid.error (h : Grid S Δ) (he : insideRange e) (hr : 0 ≤ r) (hh : Limited H)
    (hs : Near (gridUpdate S e H) H r) :
    Near H (solution e) ((60 * Δ / 0.24 + r) / 0.07) := by
  have he' : |e| ≤ 0.001 := by
    have h₁ := he.1
    have h₂ := he.2
    norm_num [center, radius] at h₁ h₂
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have hG := solution_limited e
  have hT := solution_tame he
  have hΔ : 0 ≤ Δ := by
    obtain ⟨s, -, h₁, h₂⟩ := h.near 0 at_zero
    linarith
  set C := (60 * Δ / 0.24 + r) / 0.07 with hC
  have hC₀ : 0 ≤ C := by positivity
  have eC : 60 * Δ / 0.24 + r = 0.07 * C := by rw [hC]; field_simp
  obtain ⟨B₁, hB₁, h₁⟩ := hh
  obtain ⟨B₂, hB₂, h₂⟩ := hG
  have step : ∀ k : ℕ, Near H (solution e) (C + 0.93 ^ k * (B₁ + B₂)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have h₃ := h₁ x hx
      have h₄ := h₂ x hx
      rw [Pi.zero_apply, sub_zero] at h₃ h₄
      have h₅ := mul_nonneg (weight_pos x).le hC₀
      rw [pow_zero, one_mul]
      refine (abs_sub _ _).trans ?_
      linarith
    | succ k ih =>
      intro x hx
      have hM : 0 ≤ C + 0.93 ^ k * (B₁ + B₂) := by positivity
      have h₃ := abs_le.mp (hs x hx)
      have h₄ := abs_le.mp (h.contract (e := e) ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩ hM ih x hx)
      have h₅ := h.loss (e := e) hT he' hx
      have h₆ := h.lower (e := e) (solution_limited e) hx
      rw [solution_eq e hx] at h₅ h₆
      have hw := (weight_bounds x).1
      have h₇ : 60 * Δ ≤ weight x * (60 * Δ / 0.24) := by
        rw [mul_div_assoc', le_div_iff₀ (by norm_num), mul_comm]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      have h₈ : weight x * (60 * Δ / 0.24) + weight x * r + weight x * (0.93 * (C + 0.93 ^ k * (B₁ + B₂)))
          = weight x * (C + 0.93 ^ (k + 1) * (B₁ + B₂)) := by
        rw [← mul_add, ← mul_add, eC]; ring
      have h₉ : 0 ≤ weight x * (60 * Δ / 0.24) := le_trans (by positivity) h₇
      rw [abs_le]
      constructor <;> linarith [h₃.1, h₃.2, h₄.1, h₄.2]
  intro x hx
  have hlim : Tendsto (fun k : ℕ => weight x * (C + 0.93 ^ k * (B₁ + B₂))) atTop
      (𝓝 (weight x * (C + 0 * (B₁ + B₂)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add
      _).const_mul _
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun k => step k x hx

/-- The error bound of the paper after convergence on the grid. -/
theorem Grid.converged (h : Grid S Δ) (he : insideRange e) (hh : Limited H)
    (hs : ∀ x, Domain x → gridUpdate S e H x = H x) :
    Near H (solution e) (60 * Δ / (0.24 * 0.07)) := by
  have := h.error he le_rfl hh fun x hx => by rw [hs x hx, sub_self, abs_zero, mul_zero]
  rwa [add_zero, div_div] at this

/-- **The root.** A small value of the fixed point at zero locates the optimal parameter. -/
theorem root_interval {d δ : ℝ} (hd : Zero d) (he : insideRange e) (h : |solution e 0| ≤ δ) :
    |e - d| ≤ 4 * δ := by
  have hc := Cert.guide.certificate Cert.tests.full
  have h₁ := abs_le.mp h
  rcases le_total e d with hed | hed
  · have := (hc.location _ hd.1).slope hed
    rw [hd.2] at this
    rw [abs_le]; constructor <;> linarith [h₁.1]
  · have := (hc.location _ he).slope hed
    rw [hd.2] at this
    rw [abs_le]; constructor <;> linarith [h₁.2]

/-- The same from a computed function on a grid. -/
theorem Grid.root (h : Grid S Δ) {d δ : ℝ} (hd : Zero d) (he : insideRange e) (hr : 0 ≤ r)
    (hh : Limited H) (hs : Near (gridUpdate S e H) H r) (h₀ : |H 0| ≤ δ) :
    |e - d| ≤ 4 * (δ + 0.24 * ((60 * Δ / 0.24 + r) / 0.07)) := by
  refine root_interval hd he ?_
  have h₁ := h.error he hr hh hs 0 at_zero
  rw [weight_zero] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (solution e 0) (H 0)
  rw [abs_sub_comm] at h₂
  linarith

end Three.Bellman

/-! ### Rational values -/

namespace Three.Cert
open Dec Three.Bellman

/-- The rational numbers inside the reals. -/
abbrev rationals : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem dec_rational (l : ℤ) (k : ℕ) : (l:ℝ) / 10 ^ k ∈ rationals :=
  div_mem (intCast_mem _ l) (pow_mem (ofNat_mem _ 10) k)

theorem eval_rational (p : Dec) {x : ℝ} (hx : x ∈ rationals) : p.eval x ∈ rationals := by
  have h : ∀ c : List ℤ, ev c x ∈ rationals := by
    intro c
    induction c with
    | nil => exact zero_mem _
    | cons a c ih => exact add_mem (intCast_mem _ a) (mul_mem hx ih)
  exact div_mem (h _) (pow_mem (ofNat_mem _ 10) _)

theorem direct_rational {x : ℝ} (hx : x ∈ rationals) : direct x ∈ rationals := by
  have hp : pR ∈ rationals := by
    have := dec_rational 639221998607 12
    norm_num at this; unfold pR; norm_num; exact this
  have hq : qR ∈ rationals := by
    have := dec_rational 90165299595258 14
    norm_num at this; unfold qR; norm_num; exact this
  have h₁ : (1.1:ℝ) ∈ rationals := by have := dec_rational 11 1; norm_num at this ⊢; exact this
  have h₂ : (0.65:ℝ) ∈ rationals := by have := dec_rational 65 2; norm_num at this ⊢; exact this
  have hB : shiftB ∈ rationals := sub_mem (eval_rational _ hp) (eval_rational _ hp)
  have hC : shiftC ∈ rationals := sub_mem (add_mem hB (eval_rational _ hq)) (eval_rational _ hq)
  have hmin : ∀ a b : ℝ, a ∈ rationals → b ∈ rationals → min a b ∈ rationals := fun a b ha hb => by
    rcases min_choice a b with h | h <;> rw [h] <;> assumption
  have hmax : ∀ a b : ℝ, a ∈ rationals → b ∈ rationals → max a b ∈ rationals := fun a b ha hb => by
    rcases max_choice a b with h | h <;> rw [h] <;> assumption
  have hu : ∀ z ∈ rationals, upward z ∈ rationals := by
    intro z hz
    unfold upward
    split_ifs
    · exact eval_rational _ hz
    · exact add_mem (eval_rational _ hz) hB
    · exact add_mem (add_mem (eval_rational _ (hmin _ _ hz h₁)) hC)
        (mul_mem h₂ (hmax _ _ (zero_mem _) (sub_mem (hmin _ _ hz (ofNat_mem _ 2)) h₁)))
  unfold direct
  split_ifs
  · exact neg_mem (hu _ (neg_mem hx))
  · exact hu _ hx

end Three.Cert

namespace Voting.Triple
open Three Three.LP Three.Bellman

/-- The explicit rule gives rational probabilities, with the formula of the program `rule.py`. -/
theorem explicit_rational {n : ℕ} (hn : 0 < n) (P : Profile n 3) (x : Fin 3) :
    explicitRule n P x = ((15 - center) / 3 + (4 + center) * (first P x / n) +
      ∑ y ∈ Finset.univ.erase x, Cert.direct (8 * totals P x y / n - 4)) / 19 ∧
    ∃ q : ℚ, explicitRule n P x = q := by
  have e : explicitRule n P x = ((15 - center) / 3 + (4 + center) * (first P x / n) +
      ∑ y ∈ Finset.univ.erase x, Cert.direct (8 * totals P x y / n - 4)) / 19 := by
    unfold explicitRule
    rw [responseRule_pos hn, programRule, add_div _ (∑ _ ∈ _, _), Finset.sum_div]
    ring
  refine ⟨e, ?_⟩
  have hc : center ∈ Cert.rationals := by
    have := Cert.dec_rational 15139814827 14
    norm_num at this; unfold center; norm_num; exact this
  have hN : ∀ k : ℕ, (k:ℝ) ∈ Cert.rationals := fun k => natCast_mem _ k
  have h : explicitRule n P x ∈ Cert.rationals := by
    rw [e]
    refine div_mem (add_mem (add_mem (div_mem (sub_mem (ofNat_mem _ 15) hc) (ofNat_mem _ 3))
      (mul_mem (add_mem (ofNat_mem _ 4) hc) (div_mem (hN _) (hN _)))) (sum_mem fun y _ => ?_))
      (ofNat_mem _ 19)
    exact Cert.direct_rational (sub_mem (div_mem (mul_mem (ofNat_mem _ 8) (hN _)) (hN _))
      (ofNat_mem _ 4))
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.symm⟩

end Voting.Triple
#print axioms Three.Bellman.uniform_grid
#print axioms Three.Bellman.Grid.converged
#print axioms Three.Bellman.Grid.root
#print axioms Voting.Triple.explicit_rational
