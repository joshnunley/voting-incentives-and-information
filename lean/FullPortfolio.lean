import FullBoth

/-! # Several balanced domains at once (Proposition 11) -/

noncomputable section
open scoped ENNReal
open Filter Topology
namespace Voting

section
variable {Λ : Type*} [Fintype Λ] [Nonempty Λ]

/-- The reward of equation (4), the largest shortfall price among the domains. -/
def manyReward (g : Λ → ℕ → ℝ) (d : Λ → ℝ) (j : ℕ) (X : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l => capReward (g l) (d l) j X

theorem manyReward_ge (g : Λ → ℕ → ℝ) (d : Λ → ℝ) (l : Λ) (j : ℕ) (X : ℝ) :
    capReward (g l) (d l) j X ≤ manyReward g d j X :=
  Finset.le_sup' (fun l => capReward (g l) (d l) j X) (Finset.mem_univ l)

theorem manyReward_attained (g : Λ → ℕ → ℝ) (d : Λ → ℝ) (j : ℕ) (X : ℝ) :
    ∃ l, manyReward g d j X = capReward (g l) (d l) j X := by
  obtain ⟨l, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Λ))
    fun l => capReward (g l) (d l) j X
  exact ⟨l, h⟩

/-- A list of value more than `1/4` leaves no room for the targets. -/
theorem many_necessary {D : Λ → ∀ m, Domain m} {g : Λ → ℕ → ℝ} {d : Λ → ℝ}
    (hg₀ : ∀ l j, 0 < g l j) (hd : ∀ l, 0 < d l)
    (hD : ∀ l m j, j < m → Flat (D l m) (j + 1) (g l j))
    (hD' : ∀ l m k, 0 < k → k ≤ m → Flat (D l m) k (1 / (k:ℝ)))
    {f : ∀ m, Rule m} (hf : ∀ m, 0 < m → (f m).Valid)
    (h : ∀ ε : ℝ, 0 < ε → ∀ l, ∀ᶠ m : ℕ in atTop,
      distortion (f m) (D l m) ≤ ENNReal.ofReal ((1 + ε) * (√m / d l))) (r : ℕ) :
    ListBound (manyReward g d) r (1 / 4) := by
  classical
  intro x hx
  by_contra hF
  push Not at hF
  choose l hl using fun j : ℕ => manyReward_attained g d j (cum x j)
  -- keep only the positions with a positive payoff
  let z : ℕ → ℝ := fun j => if cum x j < d (l j) then x j else 0
  have hz : ∀ j, 0 ≤ z j := fun j => by simp only [z]; split_ifs; exacts [hx j, le_rfl]
  have hzx : ∀ j, cum z j ≤ cum x j := fun j => Finset.sum_le_sum fun i _ => by
    simp only [z]; split_ifs; exacts [le_rfl, hx i]
  let e : ℕ → ℝ := fun j => g (l j) j
  set A := ∑ j ∈ Finset.range r, d (l j) * e j * z j with hA
  set Q := ∑ j ∈ Finset.range r, e j * z j * cum z j with hQ
  have hAQ : 1 / 4 < A - Q := by
    refine hF.trans_le ?_
    rw [hA, hQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hl j, capReward]
    by_cases hj : cum x j < d (l j)
    · have hzj : z j = x j := if_pos hj
      rw [max_eq_left (by linarith), hzj]
      have := mul_le_mul_of_nonneg_left (hzx j) (mul_nonneg (hg₀ (l j) j).le (hx j))
      simp only [e]
      linarith
    · have hzj : z j = 0 := if_neg hj
      rw [max_eq_right (by linarith), hzj]
      simp
  have hQ0 : 0 < Q := by
    obtain ⟨j, hj, hne⟩ : ∃ j ∈ Finset.range r, z j ≠ 0 := by
      by_contra hc
      push Not at hc
      have h₁ : A = 0 := Finset.sum_eq_zero fun j hj => by rw [hc j hj, mul_zero]
      have h₂ : Q = 0 := Finset.sum_eq_zero fun j hj => by rw [hc j hj, mul_zero, zero_mul]
      rw [h₁, h₂] at hAQ
      norm_num at hAQ
    have hzp : 0 < z j := (hz j).lt_of_ne (Ne.symm hne)
    refine lt_of_lt_of_le (mul_pos (mul_pos (hg₀ (l j) j) hzp) (hzp.trans_le (le_cum hz j)))
      (Finset.single_le_sum (f := fun j => e j * z j * cum z j) (fun i _ => ?_) hj)
    exact mul_nonneg (mul_nonneg (hg₀ _ _).le (hz i)) (cum_nonneg hz i)
  have hAp : 0 < A := by linarith
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [hA, h0] at hAp; simp at hAp
    · exact h0
  -- the ratio `A/√Q` exceeds one
  have hratio : √Q < A := by
    refine (Real.sqrt_lt' hAp).mpr ?_
    have := mul_lt_mul_of_pos_left hAQ (by linarith : 0 < 4 * Q)
    nlinarith only [sq_nonneg (A - 2 * Q), this]
  have hsQ : 0 < √Q := Real.sqrt_pos.mpr hQ0
  obtain ⟨η, hη₀, hη₁, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1 + η) * √Q < (1 - η) * A := by
    refine ⟨(A - √Q) / (2 * (A + √Q)), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · have : (A - √Q) / (2 * (A + √Q)) * (A + √Q) = (A - √Q) / 2 := by
        have : A + √Q ≠ 0 := by linarith
        field_simp
      linarith
  have hsum : ∀ F : ℕ → ℝ, ∑ j : Fin r, F j = ∑ j ∈ Finset.range r, F j := fun F =>
    Fin.sum_univ_eq_sum_range F r
  set R := ∑ i : Fin r, z i + ∑ i : Fin r, tail (fun j : Fin r => e j) (fun j => z j) i with hR
  have hev : ∀ᶠ m : ℕ in atTop, R / √Q * √m + 2 * r ≤ η * m := by
    have h₁ : Tendsto (fun m : ℕ => R / √Q * (√(m:ℝ))⁻¹ + 2 * r * ((m:ℝ))⁻¹) atTop (𝓝 0) := by
      have t₁ : Tendsto (fun m : ℕ => (√(m:ℝ))⁻¹) atTop (𝓝 0) :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      have t₂ : Tendsto (fun m : ℕ => ((m:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
      simpa using (t₁.const_mul (R / √Q)).add (t₂.const_mul (2 * (r:ℝ)))
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp h₁).2 η hη₀] with m hm hlt
    have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
    have := mul_lt_mul_of_pos_right hlt hmR
    rw [add_mul, mul_assoc, mul_assoc (2 * (r:ℝ)), inv_mul_cancel₀ hmR.ne'] at this
    have e₁ : (√(m:ℝ))⁻¹ * m = √m := by
      rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hmR.le]
    rw [e₁] at this
    linarith
  have hall : ∀ᶠ m : ℕ in atTop, ∀ l,
      distortion (f m) (D l m) ≤ ENNReal.ofReal ((1 + η) * (√m / d l)) :=
    eventually_all.mpr (h η hη₀)
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hev.and (hall.and (eventually_ge_atTop r))).exists
  have hm : 0 < m := by omega
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
  set σ := (1 - η) * (√(m:ℝ) / √Q) with hσ
  have hσ0 : 0 < σ := mul_pos (by linarith) (div_pos hs hsQ)
  have hPz : ∑ j : Fin r, d (l j) * e j * z j = A := hsum fun j => d (l j) * e j * z j
  have hQz : ∑ i : Fin r, z i * tail (fun j : Fin r => e j) (fun j => z j) i = Q := by
    rw [sum_tail, hQ, ← hsum fun j => e j * z j * cum z j]
    exact Finset.sum_congr rfl fun j _ => by rw [sum_fin_le]
  have hR0 : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun i _ => hz i)
    (Finset.sum_nonneg fun i _ => tail_nonneg (fun j => (hg₀ _ _).le) (fun j => hz _) i)
  obtain ⟨n, hn, P, hP⟩ := groups_profile (m := m) (D := fun j : Fin r => D (l j) m)
    (e := fun j => e j) (d := fun j => d (l j)) (x := fun j => z j) (fun j => (hg₀ _ _).le)
    (fun j => (hd _).le) (fun j => hz j) (fun j => hD _ _ _ (by omega))
    (fun j k hk => hD' _ _ _ (by omega)) hσ0 (by
      rw [hQz]
      have h₁ : σ ^ 2 * Q = (1 - η) ^ 2 * m := by
        rw [hσ, mul_pow, div_pow, Real.sq_sqrt hmR.le, Real.sq_sqrt hQ0.le]
        field_simp
      have h₂ : σ * R ≤ R / √Q * √m := by
        have : σ * R = (1 - η) * (R / √Q * √m) := by rw [hσ]; ring
        rw [this]
        exact mul_le_of_le_one_left (mul_nonneg (div_nonneg hR0 hsQ.le) hs.le) (by linarith)
      rw [h₁]
      have h₃ : (1 - η) ^ 2 * (m:ℝ) ≤ (1 - η) * m :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hη₀, hη₁]) hmR.le
      linarith) (by rw [hPz]; exact hAp)
  obtain ⟨j, u, hu, a, h₁, h₂⟩ := hP (f m n P) (hf m hm n P)
  rw [hPz] at h₁
  have h₃ := (distortion_le_iff (hf m hm) (mul_pos (by linarith) (div_pos hs (hd _)))).mp
    (hm₂ (l j)) n hn P u hu a
  have h₄ : 0 < expected (f m n P) u :=
    pos_of_mul_pos_right (h₂.trans_le h₃) (mul_pos (by linarith) (div_pos hs (hd _))).le
  have h₅ : σ * A * expected (f m n P) u ≤ (1 + η) * √m * expected (f m n P) u := by
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₃ (hd _).le).trans (le_of_eq ?_))
    have := (hd (l j)).ne'
    field_simp
  have h₆ := le_of_mul_le_mul_right h₅ h₄
  have h₇ : σ * A = (1 - η) * A * √m / √Q := by rw [hσ]; ring
  rw [h₇, div_le_iff₀ hsQ] at h₆
  have h₈ := mul_lt_mul_of_pos_right hη hs
  linarith

/-- The program with several domains suffices at every finite `m`. -/
theorem many_sufficient {m : ℕ} [NeZero m] {D : Λ → Domain m} {g : Λ → ℕ → ℝ} {d : Λ → ℝ}
    (hg₀ : ∀ l j, 0 ≤ g l j) (hd : ∀ l, 0 < d l) (hcap : ∀ l, Capped (D l) (g l))
    (hbal : ∀ l, ∀ u ∈ D l, (∀ a, 0 ≤ u a) → u ∈ balanced m)
    (hF : ListBound (manyReward g d) m (1 / 4)) :
    ∃ f : Rule m, f.Valid ∧ ∀ l, distortion f (D l) ≤ ENNReal.ofReal (√m / d l) := by
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
  have hs2 : (m:ℝ) = √m * √m := (Real.mul_self_sqrt hmR.le).symm
  obtain ⟨f, hf, h⟩ := exists_rule (m := m) (D := D) (c := fun l => √m / d l) (by
    intro n hn P
    obtain ⟨μ, hμ, hsμ, h⟩ := sufficient hn P hg₀ hcap d uniform_lottery (inv_pos.mpr hmR)
      (fun l u hu => uniform_welfare hn hu fun i => (hbal l _ (hu i).1 (hu i).2.1).2)
      (φ := manyReward g d) (fun l j X => manyReward_ge g d l j X) (F := 1 / 4) (by norm_num) hF
      (half_pos hs)
    have e₁ : √(m:ℝ) / 2 + 1 / 4 / (√m / 2 * (m:ℝ)⁻¹) = √m := by
      have : 1 / 4 / (√(m:ℝ) / 2 * (m:ℝ)⁻¹) = √m / 2 := by
        rw [div_eq_iff (by positivity)]
        rw [show √(m:ℝ) / 2 * (√m / 2 * (m:ℝ)⁻¹) = (√m * √m) * (m:ℝ)⁻¹ / 4 by ring, ← hs2,
          mul_inv_cancel₀ hmR.ne']
      rw [this]; ring
    rw [e₁] at hsμ
    obtain ⟨l₀⟩ := ‹Nonempty Λ›
    have hz := fun l => normalize (D := D l) (P := P) hμ hs hsμ
    exact ⟨_, (hz l₀).1, fun l u hu a => (hz l).2 _ (hd l) u hu a (h l u hu a)⟩)
  exact ⟨f, hf, fun l => (distortion_le_iff hf (div_pos hs (hd l))).mpr (h l)⟩

/-- **Proposition 11 (portfolio criterion).** Finitely many balanced domains with rank caps
`1/j ≤ g_{lj} ≤ 1` and both flat prefix assignments have a single rule with distortions
`(1+o(1))√m/d_l` if and only if every finite list has value at most `1/4`. -/
theorem portfolio {D : Λ → ∀ m, Domain m} {g : Λ → ℕ → ℝ} {d : Λ → ℝ}
    (hg : ∀ l (j : ℕ), 1 / ((j:ℝ) + 1) ≤ g l j) (hd : ∀ l, 0 < d l)
    (hcap : ∀ l m, Capped (D l m) (g l))
    (hbal : ∀ l m, ∀ u ∈ D l m, (∀ a, 0 ≤ u a) → u ∈ balanced m)
    (hD : ∀ l m j, j < m → Flat (D l m) (j + 1) (g l j))
    (hD' : ∀ l m k, 0 < k → k ≤ m → Flat (D l m) k (1 / (k:ℝ))) :
    (∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid) ∧ ∀ ε : ℝ, 0 < ε → ∀ l, ∀ᶠ m : ℕ in atTop,
      distortion (f m) (D l m) ≤ ENNReal.ofReal ((1 + ε) * (√m / d l))) ↔
    ∀ m, ListBound (manyReward g d) m (1 / 4) := by
  have hg₀ : ∀ l j, 0 < g l j := fun l j => lt_of_lt_of_le (by positivity) (hg l j)
  constructor
  · rintro ⟨f, hf, h⟩ r
    exact many_necessary hg₀ hd hD hD' hf h r
  · intro hF
    have key : ∀ m : ℕ, ∃ f : Rule m, 0 < m → f.Valid ∧
        ∀ l, distortion f (D l m) ≤ ENNReal.ofReal (√m / d l) := by
      intro m
      by_cases hm : 0 < m
      · have : NeZero m := ⟨hm.ne'⟩
        obtain ⟨f, hf⟩ := many_sufficient (fun l j => (hg₀ l j).le) hd (fun l => hcap l m)
          (fun l => hbal l m) (hF m)
        exact ⟨f, fun _ => hf⟩
      · exact ⟨fun _ _ _ => 0, fun h => absurd h hm⟩
    choose f hf using key
    refine ⟨f, fun m hm => (hf m hm).1, fun ε hε l => ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    refine ((hf m hm).2 l).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left (div_nonneg (Real.sqrt_nonneg _) (hd l).le) (by linarith)

end

/-- The two targets differ, since `κ < √2`. -/
theorem kappa_lt : kappa < √2 := by
  have h : expConst < 1 / 2 := by
    rw [← stationary_zero, stationary, div_lt_iff₀ (by have := rest_pos 0; linarith)]
    have h₁ : rest 1 = drop 0 := by rw [rest_succ]; simp
    have h₂ : rest 1 = rest 0 - moment 1 := by simp [rest]
    linarith [moment_pos 1]
  unfold kappa
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [mul_pow, Real.sq_sqrt expConst_pos.le]
  linarith

theorem balanced_flat {m k : ℕ} (hk : 0 < k) {h : ℝ} (h₁ : h ≤ 1) (h₀ : 0 ≤ h)
    (h₂ : 1 ≤ k * h) : Flat (balanced m) k h := by
  intro S hS
  refine ⟨fun a => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [h₁, zero_le_one]
  · have _ := hk
    have _ := h₀
    rw [flat_sum, hS]; exact h₂

/-- The unit-sum domain and the balanced domain, indexed by `Bool`. -/
def wideDomain : Bool → ∀ m, Domain m
  | true, m => unitSum m
  | false, m => balanced m

/-- Sum of `N` equal steps of a flat list. -/
theorem equal_steps (N : ℕ) (δ : ℝ) :
    ∑ i ∈ Finset.range N, δ * (N * δ - (i + 1) * δ) = (N * δ) ^ 2 / 2 - N * δ ^ 2 / 2 := by
  have h : ∀ c : ℝ, ∑ i ∈ Finset.range N, δ * (c * δ - (i + 1) * δ) =
      N * c * δ ^ 2 - N * (N + 1) / 2 * δ ^ 2 := by
    intro c
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h]; ring

/-- The combined list exceeds `1/4`. -/
theorem wide_value : ∃ m, ¬ ListBound (manyReward pairCap pairTarget) m (1 / 4) := by
  set a := pairTarget true with ha
  set b := pairTarget false with hb
  have hab : b < a := one_div_lt_one_div_of_lt kappa_pos kappa_lt
  have hb0 : 0 < b := pairTarget_pos false
  have hb2 : b ^ 2 / 2 = 1 / 4 := target_range
  have h2 : a ≤ √2 * b := target_order.2
  have hc : 0 < 2 * b - a := by
    have : √2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
    nlinarith only [h2, this, hb0]
  set c := 2 * b - a with hcdef
  obtain ⟨N, hN⟩ := exists_nat_gt (c ^ 2 / (a - b) ^ 2)
  have hgap : 0 < (a - b) ^ 2 := by have : 0 < a - b := by linarith
                                    positivity
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set δ := c / N with hδ
  have hNδ : N * δ = c := by rw [hδ]; field_simp
  let x : ℕ → ℝ := fun j => if j = 0 then a - b else δ
  have hx : ∀ j, 0 ≤ x j := fun j => by
    simp only [x]; split_ifs
    · linarith
    · positivity
  refine ⟨N + 1, fun h => ?_⟩
  have h := h x hx
  have hcum : ∀ i, cum x (i + 1) = a - b + (i + 1) * δ := by
    intro i
    rw [cum_shift]
    simp [x, cum]
  rw [score, Finset.sum_range_succ'] at h
  have h₀ : (a - b) * b ≤ x 0 * manyReward pairCap pairTarget 0 (cum x 0) := by
    have := manyReward_ge pairCap pairTarget true 0 (cum x 0)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (hx 0))
    have h₁ : x 0 = a - b := if_pos rfl
    rw [cum_zero, h₁, capReward, ← ha, show a - (a - b) = b by ring, max_eq_left hb0.le]
    simp [pairCap, recip]
  have h₁ : ∑ i ∈ Finset.range N, δ * (N * δ - (i + 1) * δ) ≤
      ∑ i ∈ Finset.range N, x (i + 1) * manyReward pairCap pairTarget (i + 1) (cum x (i + 1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := manyReward_ge pairCap pairTarget false (i + 1) (cum x (i + 1))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (hx _))
    have h₂ : x (i + 1) = δ := if_neg (Nat.succ_ne_zero i)
    rw [h₂, hcum, capReward, ← hb]
    simp only [pairCap, one_mul]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le_max_left _ _)) (by positivity)
    rw [hNδ, hcdef]; ring
  rw [equal_steps, hNδ] at h₁
  have h₃ : N * δ ^ 2 < (a - b) ^ 2 := by
    have : N * δ ^ 2 = c ^ 2 / N := by rw [hδ]; field_simp
    rw [this, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hgap] at hN
    linarith
  have h₄ : (a - b) * b + c ^ 2 / 2 = 1 / 4 + (a - b) ^ 2 / 2 := by
    rw [← hb2, hcdef]; ring
  linarith

/-- **Proposition 11, final claim.** No rule attains both the unit-sum optimum and the
balanced optimum to leading order. -/
theorem no_wide_rule : ¬ ∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      distortion (f m) (unitSum m) ≤ ENNReal.ofReal ((1 + ε) * (kappa * √m)) ∧
      distortion (f m) (balanced m) ≤ ENNReal.ofReal ((1 + ε) * √(2 * m)) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨m, hm⟩ := wide_value
  refine hm (many_necessary (D := wideDomain) pairCap_pos pairTarget_pos ?_ ?_ hf ?_ m)
  · intro l m j _
    cases l
    · exact balanced_flat (Nat.succ_pos j) le_rfl zero_le_one (by simp [pairCap])
    · have := unitSum_flat (m := m) (Nat.succ_pos j)
      push_cast at this
      exact this
  · intro l m k hk _
    have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
    cases l
    · refine balanced_flat hk ?_ (by positivity) (by field_simp; exact le_rfl)
      rw [div_le_one hkR]
      exact_mod_cast hk
    · exact unitSum_flat hk
  · intro ε hε l
    filter_upwards [h ε hε] with m hm
    cases l
    · refine hm.2.trans (le_of_eq ?_)
      rw [pairTarget, Real.sqrt_mul two_pos.le]
      congr 1; field_simp
    · refine hm.1.trans (le_of_eq ?_)
      rw [pairTarget]
      congr 1; field_simp

/-! ## Budgets between one and `T` -/

/-- Entries at most one and total between one and `T`. -/
def budget (T : ℝ) (m : ℕ) : Domain m := {u | (∀ a, u a ≤ 1) ∧ 1 ≤ ∑ a, u a ∧ ∑ a, u a ≤ T}

/-- The caps `min(1, T/j)` with positions counted from zero. -/
def budgetCap (T : ℝ) (j : ℕ) : ℝ := min 1 (T / (j + 1))

/-- The example after Theorem 7: utility budgets between one and `T`. -/
theorem budget_optimal {m : ℕ} [NeZero m] {T : ℝ} (hT : 1 ≤ T) :
    ENNReal.ofReal (2 * √(m * capValue (budgetCap T) m) - 10 * (m:ℝ) ^ (1 / 4 : ℝ)) ≤
        optimal (budget T m) ∧
      optimal (budget T m) ≤ ENNReal.ofReal (2 * √(m * capValue (budgetCap T) m)) := by
  have hflat : ∀ k : ℕ, 0 < k → ∀ h : ℝ, h ≤ 1 → 1 ≤ k * h → k * h ≤ T → Flat (budget T m) k h := by
    intro k _ h h₁ h₂ h₃ S hS
    refine ⟨fun a => ?_, ?_, ?_⟩
    · dsimp only; split_ifs; exacts [h₁, zero_le_one]
    · rw [flat_sum, hS]; exact h₂
    · rw [flat_sum, hS]; exact h₃
  refine rank_caps ?_ (fun j => ?_) (fun j => min_le_left _ _) ?_ (fun u hu _ => hu.2.1) ?_ ?_
  · intro i j hij
    refine min_le_min le_rfl (div_le_div_of_nonneg_left (by linarith) (by positivity) ?_)
    exact_mod_cast Nat.succ_le_succ hij
  · refine le_min ?_ (div_le_div_of_nonneg_right hT (by positivity))
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · intro p u hu hc a
    refine le_min (hu.1 a) ?_
    rw [le_div_iff₀ (by positivity)]
    linarith [prefix_mass hc a, hu.2.2]
  · intro j _
    have hj : (0:ℝ) < j + 1 := by positivity
    have e : ((j + 1 : ℕ) : ℝ) * budgetCap T j = min ((j:ℝ) + 1) T := by
      rw [budgetCap, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
      push_cast
      rw [mul_one, mul_div_cancel₀ _ hj.ne']
    refine hflat _ (Nat.succ_pos j) _ (min_le_left _ _) ?_ ?_
    · rw [e]; exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) j]) hT
    · rw [e]; exact min_le_right _ _
  · intro k hk _
    have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have e : (k:ℝ) * (1 / k) = 1 := by field_simp
    refine hflat k hk _ ?_ e.ge (e.le.trans hT)
    rw [div_le_one hkR]
    exact_mod_cast hk

end Voting
#print axioms Voting.portfolio
#print axioms Voting.no_wide_rule
#print axioms Voting.budget_optimal
