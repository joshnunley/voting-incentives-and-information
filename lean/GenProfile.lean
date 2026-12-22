import GenElect

/-! # A hard profile from a plan

The weights of a plan give group sizes and comparison weights for `typed_groups`. -/

noncomputable section
open Finset
namespace Voting.Gen
variable {L A : Type*} [Fintype A] {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ}

/-- **A hard profile.** If the objective of a plan is at least `W` for every `t > 0`, there is one
profile on which every lottery fails in some scenario by about `W √m`. -/
theorem elect (h : Caps m g a d) (hm : 0 < m) (hR : 1 ≤ R) (P : Plan L A m R) {W δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hW : ∀ t, 0 < t → W ≤ P.cost g a d t) (hWp : δ + ε < W)
    {D : L → Domain m}
    (hD : ∀ l j, 1 ≤ j → j < m → ∃ e, 0 ≤ e ∧ g l j ≤ (1 + ε) * e ∧ Flat (D l) j e)
    (hD' : ∀ l j, 1 ≤ j → j < m → ∃ e, 0 ≤ e ∧ e * a l j ≤ 1 + ε ∧ Flat (D l) j e)
    (hs₁ : (1 + ε) * (2 * (√(m:ℝ) * R / δ) + Fintype.card A * R) ≤ ε * m)
    (hs₂ : (Fintype.card A : ℝ) * R ≤ ε * √(m:ℝ)) :
    ∃ (N : ℕ) (_ : 0 < N) (Q : Profile N m), ∀ p : Fin m → ℝ, Lottery p →
      ∃ l, ∃ u : Fin N → Util m, Admissible (D l) Q u ∧ ∃ b,
        √(m:ℝ) * ((W - δ - ε) / (1 + ε) ^ 5) * expected p u ≤ d l * welfare u b ∧
          0 < welfare u b := by
  classical
  obtain ⟨u, μ, κ, hu₀, hu₁, hustep, hμ₀, hκ₀, hκμ, hbal, hcap, hval, hκδ, hj⟩ :=
    plan_weights h hm P hδ hW
  have hhi : ∀ l j, ∃ e, 1 ≤ j → j < m → 0 ≤ e ∧ g l j ≤ (1 + ε) * e ∧ Flat (D l) j e := fun l j => by
    by_cases hc : 1 ≤ j ∧ j < m
    · obtain ⟨e, he⟩ := hD l j hc.1 hc.2; exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hc⟩
  have hlo : ∀ l j, ∃ e, 0 ≤ e ∧ (1 ≤ j → j < m → e * a l j ≤ 1 + ε ∧ Flat (D l) j e) := fun l j => by
    by_cases hc : 1 ≤ j ∧ j < m
    · obtain ⟨e, he, he'⟩ := hD' l j hc.1 hc.2; exact ⟨e, he, fun _ _ => he'⟩
    · exact ⟨0, le_rfl, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hc⟩
  choose hi hhi using hhi
  choose lo hlo₀ hlo using hlo
  set H := √(m:ℝ) with hH
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hHp : 0 < H := Real.sqrt_pos.mpr hmR
  have hHH : H * H = m := Real.mul_self_sqrt hmR.le
  have hε₁ : 0 < 1 + ε := by linarith
  have hε₂ : 1 ≤ 1 + ε := by linarith
  let r : A → ℕ := fun s => #(used κ s)
  let q : (s : A) × Fin (r s) → A × Fin m := slot κ
  let sc : (s : A) × Fin (r s) → L := fun c => P.scen (q c).1 (q c).2
  let pos : ∀ s, Fin (r s) → ℕ := fun s i => (q ⟨s, i⟩).2
  let k : (s : A) × Fin (r s) → ℕ := fun c => ⌈H * κ (q c)⌉₊
  let e : (s : A) × Fin (r s) → ℝ := fun c => hi (sc c) ((q c).2 + 1)
  have hκc : ∀ c, 0 < κ (q c) := slot_pos κ
  have huc : ∀ c, 0 < u (q c) := fun c => (mul_pos (hκc c) hδ).trans_le (hκδ _)
  have hπc : ∀ c : (s : A) × Fin (r s), 0 < P.prob c.1 := fun c => by
    have h₁ := (huc c).trans_le (hu₁ (q c))
    exact pos_of_mul_pos_left h₁ (h.g_pos _ (Nat.succ_pos _)).le
  have hkp : ∀ c, 0 < k c := fun c => Nat.ceil_pos.mpr (mul_pos hHp (hκc c))
  have hkR : ∀ c, (0:ℝ) < k c := fun c => by exact_mod_cast hkp c
  have hkl : ∀ c, H * κ (q c) ≤ k c := fun c => Nat.le_ceil _
  have hku : ∀ c, (k c : ℝ) ≤ H * κ (q c) + 1 := fun c =>
    (Nat.ceil_lt_add_one (mul_pos hHp (hκc c)).le).le
  -- few slots
  have hr : ∀ s, r s ≤ R := fun s => by
    refine le_trans ?_ (P.few s)
    refine card_le_card_of_injOn (fun j : Fin m => (j:ℕ)) (fun j hj' => ?_) fun _ _ _ _ => Fin.ext
    have h₁ : 0 < κ (s, j) := (mem_filter.mp hj').2
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨j.isLt, fun h₀ => ?_⟩
    have h₂ := (mul_pos h₁ hδ).trans_le (hκδ (s, j))
    rw [hustep (s, j) h₀] at h₂
    exact lt_irrefl _ h₂
  have hcard : (Fintype.card ((s : A) × Fin (r s)) : ℝ) ≤ Fintype.card A * R := by
    rw [Fintype.card_sigma]
    push_cast
    refine (sum_le_sum fun s _ => ?_ : _ ≤ ∑ _s : A, (R:ℝ)).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
    rw [Fintype.card_fin]
    exact_mod_cast hr s
  have hκsum : ∑ c, κ (q c) ≤ R / δ := by
    rw [le_div_iff₀ hδ, sum_mul]
    calc ∑ c, κ (q c) * δ ≤ ∑ c : (s : A) × Fin (r s), P.prob c.1 := sum_le_sum fun c _ => by
          refine (hκδ _).trans ((hu₁ _).trans ?_)
          exact mul_le_of_le_one_right (P.prob_nonneg _) (h.g_le _ _ (Nat.succ_pos _))
      _ = ∑ s, (r s : ℝ) * P.prob s := by
          rw [Fintype.sum_sigma]
          refine sum_congr rfl fun s _ => ?_
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ s, (R:ℝ) * P.prob s := sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr s) (P.prob_nonneg s)
      _ = R := by rw [← mul_sum, P.prob_sum, mul_one]
  have hM : ((∑ c, k c : ℕ) : ℝ) ≤ H * R / δ + Fintype.card A * R := by
    push_cast
    calc ∑ c, (k c : ℝ) ≤ ∑ c, (H * κ (q c) + 1) := sum_le_sum fun c _ => hku c
      _ = H * ∑ c, κ (q c) + Fintype.card ((s : A) × Fin (r s)) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hκsum hHp.le
          rw [← mul_div_assoc] at this
          linarith
  have hRR : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hHδ : H / δ ≤ H * R / δ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hHp.le hRR) hδ.le
  have hHδ₀ : 0 < H / δ := div_pos hHp hδ
  have hAR : (0:ℝ) ≤ Fintype.card A * R := by positivity
  have hs₃ : 2 * (H * R / δ) + Fintype.card A * R ≤ m := by
    have h₁ : 0 ≤ 2 * (H * R / δ) + Fintype.card A * R := by linarith
    have h₂ : (1 + ε) * (2 * (H * R / δ) + Fintype.card A * R) ≤ (1 + ε) * m := by linarith
    exact le_of_mul_le_mul_left h₂ hε₁
  have hMm : ∑ c, k c ≤ m := by
    have : ((∑ c, k c : ℕ) : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨F, hF⟩ : ∃ F, ∑ c, k c + F = m := ⟨m - ∑ c, k c, by omega⟩
  have hFR : ((∑ c, k c : ℕ) : ℝ) + F = m := by exact_mod_cast hF
  have hFH : H / δ ≤ F := by linarith
  have hF₀ : 0 < F := by
    have : (0:ℝ) < F := hHδ₀.trans_le hFH
    exact_mod_cast this
  have hFm : (m:ℝ) ≤ (1 + ε) * F := by
    have h₁ : (1 + ε) * ((∑ c, k c : ℕ) : ℝ) ≤ ε * m := by
      refine (mul_le_mul_of_nonneg_left ?_ hε₁.le).trans hs₁
      linarith
    have h₂ : (F:ℝ) = m - ((∑ c, k c : ℕ) : ℝ) := by linarith
    rw [h₂]; linarith
  have hposF : ∀ c : (s : A) × Fin (r s), ((q c).2:ℕ) + 1 ≤ F := fun c => by
    have h₁ := hj (q c) (hκc c)
    rw [div_mul_eq_mul_div, div_le_one hHp, ← le_div_iff₀ hδ] at h₁
    have : (((q c).2 + 1 : ℕ) : ℝ) ≤ F := by push_cast; linarith
    exact_mod_cast this
  have hFlt : ∀ _ : (s : A) × Fin (r s), F < m := fun c => by
    have := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ c)
    have := hkp c
    omega
  have he : ∀ c, 0 ≤ e c ∧ g (sc c) ((q c).2 + 1) ≤ (1 + ε) * e c ∧ Flat (D (sc c)) ((q c).2 + 1) (e c) :=
    fun c => hhi _ _ (Nat.succ_pos _) ((hposF c).trans_lt (hFlt c))
  have hep : ∀ c, 0 < e c := fun c => by
    have h₁ := (h.g_pos (sc c) (Nat.succ_pos (q c).2)).trans_le (he c).2.1
    exact pos_of_mul_pos_right h₁ hε₁.le
  -- lengths and heights on the other ballots
  let len : (s : A) × Fin (r s) → A → ℕ := fun c s => min (P.len s (sc c)) F
  let ht : (s : A) × Fin (r s) → A → ℝ := fun c s => lo (sc c) (len c s)
  have hlen₁ : ∀ c s, 1 ≤ len c s := fun c s => le_min (P.len_pos _ _) hF₀
  have hlenm : ∀ c s, len c s < m := fun c s => (min_le_left _ _).trans_lt (P.len_lt _ _)
  have hshort : ∀ c s, ht c s ≤ (1 + ε) ^ 2 / a (sc c) (P.len s (sc c)) ∧
      ht c s * (len c s : ℕ) ≤ (1 + ε) * (P.len s (sc c) / a (sc c) (P.len s (sc c))) := fun c s =>
    shorten h hε (sc c) hF₀ hFm (P.len_pos _ _) (P.len_lt _ _) (hlo₀ _ _)
      (hlo _ _ (hlen₁ c s) (hlenm c s)).1
  -- frequencies
  obtain ⟨n, hn, hn'⟩ := frequencies P.prob_nonneg P.prob_sum hε
  have hnR : (0:ℝ) < ∑ s, (n s : ℝ) := by exact_mod_cast hn
  let ν : A → ℝ := fun s => n s / ∑ s, (n s : ℝ)
  have hν : ∀ s, ν s * ∑ s, (n s : ℝ) = n s := fun s => div_mul_cancel₀ _ hnR.ne'
  have hν₀ : ∀ s, 0 ≤ ν s := fun s => div_nonneg (Nat.cast_nonneg _) hnR.le
  have hν₁ : ∀ s, P.prob s ≤ (1 + ε) * ν s := fun s => by
    refine le_of_mul_le_mul_right ?_ hnR
    rw [mul_assoc, hν]; exact (hn' s).1
  have hν₂ : ∀ s, ν s ≤ (1 + ε) * P.prob s := fun s => by
    refine le_of_mul_le_mul_right ?_ hnR
    rw [mul_assoc, hν]; exact (hn' s).2
  -- comparison weights
  let x : (s : A) × Fin (r s) → ℝ := fun c => H * κ (q c) / k c
  have hx₀ : ∀ c, 0 ≤ x c := fun c => (div_pos (mul_pos hHp (hκc c)) (hkR c)).le
  have hx₁ : ∀ c, x c ≤ 1 := fun c => (div_le_one (hkR c)).mpr (hkl c)
  let ω : (s : A) × Fin (r s) → ℝ := fun c => μ (q c) * u (q c) / (P.prob c.1 * e c) * x c
  have hω₀ : ∀ c, 0 ≤ ω c := fun c => mul_nonneg (div_nonneg (mul_nonneg (hμ₀ _) (hu₀ _))
    (mul_pos (hπc c) (hep c)).le) (hx₀ c)
  have hω₁ : ∀ c, ω c * (P.prob c.1 * e c) = μ (q c) * u (q c) * x c := fun c => by
    have := (mul_pos (hπc c) (hep c)).ne'
    simp only [ω]
    rw [mul_right_comm, div_mul_cancel₀ _ this]
  have hω₂ : ∀ c, k c * ω c ≤ (1 + ε) * (H * (κ (q c) * μ (q c))) := fun c => by
    have h₁ : k c * x c = H * κ (q c) := mul_div_cancel₀ _ (hkR c).ne'
    have h₂ : u (q c) / (P.prob c.1 * e c) ≤ 1 + ε := by
      rw [div_le_iff₀ (mul_pos (hπc c) (hep c))]
      refine (hu₁ _).trans ?_
      have := mul_le_mul_of_nonneg_left (he c).2.1 (hπc c).le
      calc P.prob (q c).1 * g (P.scen (q c).1 (q c).2) ((q c).2 + 1) ≤ P.prob c.1 * ((1 + ε) * e c) := this
        _ = _ := by ring
    have h₃ : k c * ω c = H * (κ (q c) * μ (q c)) * (u (q c) / (P.prob c.1 * e c)) := by
      simp only [ω]
      calc _ = μ (q c) * u (q c) / (P.prob c.1 * e c) * (k c * x c) := by ring
        _ = _ := by rw [h₁]; ring
    rw [h₃, mul_comm (1 + ε)]
    exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg hHp.le (mul_nonneg (hκ₀ _) (hμ₀ _)))
  have hexc : ∀ l c, 0 ≤ exc P a l c := fun l c => by
    unfold exc
    refine div_nonneg (mul_nonneg (mul_nonneg hHp.le (P.prob_nonneg _)) ?_) (h.a_pos _ (P.len_pos _ _)).le
    split_ifs <;> norm_num
  have hord : ∀ c c' : A × Fin m, (0:ℝ) ≤ ord c c' := fun c c' => by unfold ord; split_ifs <;> norm_num
  have hμu : ∀ c, 0 ≤ μ c * u c := fun c => mul_nonneg (hμ₀ c) (hu₀ c)
  have hκμ₀ : ∀ c, 0 ≤ κ c * μ c := fun c => mul_nonneg (hκ₀ c) (hμ₀ c)
  set B : ℝ := (1 + ε) ^ 4 / H with hB
  have hBp : 0 < B := div_pos (pow_pos hε₁ 4) hHp
  have hp4 : 1 + ε ≤ (1 + ε) ^ 4 := le_self_pow₀ hε₂ (by norm_num)
  have hp3 : 1 + ε ≤ (1 + ε) ^ 3 := le_self_pow₀ hε₂ (by norm_num)
  -- a member
  have hmem : ∀ c₀ : (s : A) × Fin (r s), ν c₀.1 * (∑ j with c₀.2 ≤ j, ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩ +
      ∑ c, k c * (ω c * if pos c₀.1 c₀.2 < len c c₀.1 then ht c c₀.1 else 0)) ≤ B * k c₀ := by
    intro c₀
    have t₁ : ν c₀.1 * ∑ j with c₀.2 ≤ j, ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩ ≤
        (1 + ε) * ∑ c, if 0 < κ c then ord c (q c₀) * (μ c * u c) else 0 := by
      rw [← sum_tail κ (fun c => μ c * u c) c₀, mul_sum, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h₁ := hω₁ ⟨c₀.1, j⟩
      have h₂ := mul_nonneg (hω₀ ⟨c₀.1, j⟩) (hep ⟨c₀.1, j⟩).le
      calc ν c₀.1 * (ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩) ≤ (1 + ε) * P.prob c₀.1 * (ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩) :=
            mul_le_mul_of_nonneg_right (hν₂ _) h₂
        _ = (1 + ε) * (ω ⟨c₀.1, j⟩ * (P.prob c₀.1 * e ⟨c₀.1, j⟩)) := by ring
        _ = (1 + ε) * (μ (q ⟨c₀.1, j⟩) * u (q ⟨c₀.1, j⟩) * x ⟨c₀.1, j⟩) := by rw [← h₁]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hμu _) (hx₁ _)) hε₁.le
    have t₂ : ν c₀.1 * ∑ c, k c * (ω c * if pos c₀.1 c₀.2 < len c c₀.1 then ht c c₀.1 else 0) ≤
        (1 + ε) ^ 4 * ∑ c, if 0 < κ c then κ c * μ c * exc P a (P.scen c.1 c.2) (q c₀) else 0 := by
      rw [← sum_slot κ fun c => κ c * μ c * exc P a (P.scen c.1 c.2) (q c₀), mul_sum, mul_sum]
      refine sum_le_sum fun c _ => ?_
      change _ ≤ (1 + ε) ^ 4 * (κ (q c) * μ (q c) * exc P a (sc c) (q c₀))
      split_ifs with hc
      · have hc' : ((q c₀).2 : ℕ) < P.len (q c₀).1 (sc c) := hc.trans_le (min_le_left _ _)
        have h₁ := (hshort c c₀.1).1
        have h₂ : exc P a (sc c) (q c₀) = H * (P.prob c₀.1 * (1 / a (sc c) (P.len c₀.1 (sc c)))) := by
          unfold exc
          rw [if_pos hc']
          change √(m:ℝ) * P.prob c₀.1 * 1 / a (sc c) (P.len c₀.1 (sc c)) = _
          ring
        rw [h₂]
        have h₃ : ν c₀.1 * ht c c₀.1 ≤
            (1 + ε) * P.prob c₀.1 * ((1 + ε) ^ 2 / a (sc c) (P.len c₀.1 (sc c))) :=
          mul_le_mul (hν₂ _) h₁ (hlo₀ _ _) (mul_nonneg hε₁.le (P.prob_nonneg _))
        calc ν c₀.1 * (k c * (ω c * ht c c₀.1)) = (k c * ω c) * (ν c₀.1 * ht c c₀.1) := by ring
          _ ≤ ((1 + ε) * (H * (κ (q c) * μ (q c)))) *
              ((1 + ε) * P.prob c₀.1 * ((1 + ε) ^ 2 / a (sc c) (P.len c₀.1 (sc c)))) :=
            mul_le_mul (hω₂ c) h₃ (mul_nonneg (hν₀ _) (hlo₀ _ _))
              (mul_nonneg hε₁.le (mul_nonneg hHp.le (hκμ₀ _)))
          _ = _ := by ring
      · rw [mul_zero, mul_zero, mul_zero]
        exact mul_nonneg (pow_pos hε₁ 4).le (mul_nonneg (hκμ₀ _) (hexc _ _))
    have t₃ : (∑ c, if 0 < κ c then ord c (q c₀) * (μ c * u c) else 0) +
        (∑ c, if 0 < κ c then κ c * μ c * exc P a (P.scen c.1 c.2) (q c₀) else 0) ≤ κ (q c₀) := by
      refine le_trans ?_ (hbal (q c₀) (hκc c₀))
      rw [← sum_add_distrib]
      refine sum_le_sum fun c _ => ?_
      have h₁ := mul_nonneg (hord c (q c₀)) (hμu c)
      have h₂ := mul_nonneg (hκμ₀ c) (hexc (P.scen c.1 c.2) (q c₀))
      split_ifs <;> linarith
    have t₄ : 0 ≤ ∑ c, if 0 < κ c then ord c (q c₀) * (μ c * u c) else 0 := sum_nonneg fun c _ => by
      split_ifs
      exacts [mul_nonneg (hord _ _) (hμu c), le_rfl]
    have t₅ := mul_le_mul_of_nonneg_right hp4 t₄
    have t₆ := mul_le_mul_of_nonneg_left t₃ (pow_pos hε₁ 4).le
    have t₇ : (1 + ε) ^ 4 * κ (q c₀) ≤ B * k c₀ := by
      rw [hB, div_mul_eq_mul_div, le_div_iff₀ hHp]
      have := mul_le_mul_of_nonneg_left (hkl c₀) (pow_pos hε₁ 4).le
      linarith
    rw [mul_add]
    linarith
  -- a filler
  have hfill : ∑ c : (s : A) × Fin (r s), ω c * (ν c.1 * (e c * (pos c.1 c.2 + 1)) +
      k c * ∑ s, ν s * (ht c s * len c s)) ≤ B * F := by
    have t₁ : ∀ c : (s : A) × Fin (r s), ω c * (ν c.1 * (e c * (pos c.1 c.2 + 1)) +
        k c * ∑ s, ν s * (ht c s * len c s)) ≤ (1 + ε) ^ 3 * H *
          (μ (q c) * (u (q c) * ((((q c).2:ℕ) + 1 : ℝ) / H) + κ (q c) * bas P a (sc c))) := by
      intro c
      have h₁ : ω c * (ν c.1 * (e c * (pos c.1 c.2 + 1))) ≤
          (1 + ε) * (μ (q c) * u (q c) * (((q c).2:ℕ) + 1)) := by
        have hp : (0:ℝ) ≤ ((q c).2:ℕ) + 1 := by positivity
        calc ω c * (ν c.1 * (e c * (pos c.1 c.2 + 1))) = ν c.1 * (ω c * e c * (((q c).2:ℕ) + 1)) := by
              ring
          _ ≤ (1 + ε) * P.prob c.1 * (ω c * e c * (((q c).2:ℕ) + 1)) :=
              mul_le_mul_of_nonneg_right (hν₂ _) (mul_nonneg (mul_nonneg (hω₀ c) (hep c).le) hp)
          _ = (1 + ε) * (ω c * (P.prob c.1 * e c) * (((q c).2:ℕ) + 1)) := by ring
          _ = (1 + ε) * (μ (q c) * u (q c) * x c * (((q c).2:ℕ) + 1)) := by rw [hω₁]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (hμu _) (hx₁ _)) hp) hε₁.le
      have h₂ : ∑ s, ν s * (ht c s * len c s) ≤ (1 + ε) ^ 2 * bas P a (sc c) := by
        rw [bas, mul_sum]
        refine sum_le_sum fun s _ => ?_
        calc ν s * (ht c s * len c s) ≤ (1 + ε) * P.prob s *
              ((1 + ε) * (P.len s (sc c) / a (sc c) (P.len s (sc c)))) :=
            mul_le_mul (hν₂ s) (hshort c s).2 (mul_nonneg (hlo₀ _ _) (Nat.cast_nonneg _))
              (mul_nonneg hε₁.le (P.prob_nonneg _))
          _ = _ := by ring
      have h₃ : ω c * (k c * ∑ s, ν s * (ht c s * len c s)) ≤
          (1 + ε) ^ 3 * (H * (κ (q c) * μ (q c)) * bas P a (sc c)) := by
        calc ω c * (k c * ∑ s, ν s * (ht c s * len c s)) =
            k c * ω c * ∑ s, ν s * (ht c s * len c s) := by ring
          _ ≤ (1 + ε) * (H * (κ (q c) * μ (q c))) * ((1 + ε) ^ 2 * bas P a (sc c)) :=
            mul_le_mul (hω₂ c) h₂ (sum_nonneg fun s _ => mul_nonneg (hν₀ s)
              (mul_nonneg (hlo₀ _ _) (Nat.cast_nonneg _)))
              (mul_nonneg hε₁.le (mul_nonneg hHp.le (hκμ₀ _)))
          _ = _ := by ring
      have h₄ := mul_le_mul_of_nonneg_right hp3
        (mul_nonneg (hμu (q c)) (by positivity : (0:ℝ) ≤ ((q c).2:ℕ) + 1))
      have h₅ : (1 + ε) ^ 3 * H *
          (μ (q c) * (u (q c) * ((((q c).2:ℕ) + 1 : ℝ) / H) + κ (q c) * bas P a (sc c))) =
          (1 + ε) ^ 3 * (μ (q c) * u (q c) * (((q c).2:ℕ) + 1)) +
            (1 + ε) ^ 3 * (H * (κ (q c) * μ (q c)) * bas P a (sc c)) := by
        have := hHp.ne'
        field_simp
      rw [h₅, mul_add]
      linarith
    have hbas : ∀ l, 0 ≤ bas P a l := fun l => sum_nonneg fun s _ => mul_nonneg (P.prob_nonneg s)
      (div_nonneg (Nat.cast_nonneg _) (h.a_pos l (P.len_pos s l)).le)
    refine (sum_le_sum fun c _ => t₁ c).trans ?_
    rw [← mul_sum]
    have t₂ := sum_slot κ fun c => μ c * (u c * (((c.2:ℕ) + 1 : ℝ) / H) + κ c * bas P a (P.scen c.1 c.2))
    have t₃ : ∑ c, μ (q c) * (u (q c) * ((((q c).2:ℕ) + 1 : ℝ) / H) + κ (q c) * bas P a (sc c)) ≤ 1 := by
      refine le_trans (le_of_eq t₂) (le_trans (sum_le_sum fun c _ => ?_) hcap)
      have : 0 ≤ μ c * (u c * (((c.2:ℕ) + 1 : ℝ) / H) + κ c * bas P a (P.scen c.1 c.2)) :=
        mul_nonneg (hμ₀ c) (add_nonneg (mul_nonneg (hu₀ c) (by positivity))
          (mul_nonneg (hκ₀ c) (hbas _)))
      split_ifs
      exacts [le_rfl, this]
    have t₄ := mul_le_mul_of_nonneg_left t₃ (mul_pos (pow_pos hε₁ 3) hHp).le
    refine t₄.trans ?_
    rw [hB, mul_one, div_mul_eq_mul_div, le_div_iff₀ hHp]
    have t₅ := mul_le_mul_of_nonneg_left hFm (pow_pos hε₁ 3).le
    calc (1 + ε) ^ 3 * H * H = (1 + ε) ^ 3 * m := by rw [mul_assoc, hHH]
      _ ≤ (1 + ε) ^ 3 * ((1 + ε) * F) := t₅
      _ = _ := by ring
  -- the total target
  have hsum : (W - δ - ε) / (1 + ε) ≤ ∑ c : (s : A) × Fin (r s), ω c * (d (sc c) * (ν c.1 * e c)) := by
    have t₁ : ∀ c : (s : A) × Fin (r s), (μ (q c) * u (q c) * d (sc c) - 1 / H) / (1 + ε) ≤
        ω c * (d (sc c) * (ν c.1 * e c)) := by
      intro c
      rw [div_le_iff₀ hε₁]
      have hdp := (h.d_pos (sc c)).le
      have h₁ : ω c * (P.prob c.1 * e c) * d (sc c) ≤ ω c * (d (sc c) * (ν c.1 * e c)) * (1 + ε) := by
        have := mul_le_mul_of_nonneg_left (hν₁ c.1) (mul_nonneg (mul_nonneg (hω₀ c) (hep c).le) hdp)
        calc _ = ω c * e c * d (sc c) * P.prob c.1 := by ring
          _ ≤ _ := this
          _ = _ := by ring
      rw [hω₁] at h₁
      have h₂ : μ (q c) * u (q c) ≤ κ (q c) := by
        refine le_trans ?_ (hbal (q c) (hκc c))
        have h₃ := single_le_sum (f := fun c' => μ c' * (κ c' * exc P a (P.scen c'.1 c'.2) (q c) +
          u c' * ord c' (q c))) (fun c' _ => mul_nonneg (hμ₀ c') (add_nonneg
            (mul_nonneg (hκ₀ _) (hexc _ _)) (mul_nonneg (hu₀ _) (hord _ _)))) (mem_univ (q c))
        refine le_trans ?_ h₃
        have h₄ : ord (q c) (q c) = 1 := by simp [ord]
        have h₅ := mul_nonneg (hμ₀ (q c)) (mul_nonneg (hκ₀ (q c)) (hexc (P.scen (q c).1 (q c).2) (q c)))
        simp only [h₄]
        linarith
      have h₃ : μ (q c) * u (q c) * (1 - x c) ≤ 1 / H := by
        have h₄ : 1 - x c ≤ 1 / k c := by
          simp only [x]
          rw [one_sub_div (hkR c).ne']
          exact div_le_div_of_nonneg_right (by linarith [hku c]) (hkR c).le
        calc μ (q c) * u (q c) * (1 - x c) ≤ κ (q c) * (1 / k c) :=
              mul_le_mul h₂ h₄ (by linarith [hx₁ c]) (hκ₀ _)
          _ ≤ 1 / H := by
              rw [mul_one_div, div_le_div_iff₀ (hkR c) hHp]
              linarith [hkl c]
      have h₄ : μ (q c) * u (q c) * (1 - x c) * d (sc c) ≤ μ (q c) * u (q c) * (1 - x c) :=
        mul_le_of_le_one_right (mul_nonneg (hμu _) (by linarith [hx₁ c])) (h.d_le _)
      linarith
    refine le_trans ?_ (sum_le_sum fun c _ => t₁ c)
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    refine div_le_div_of_nonneg_right ?_ hε₁.le
    have t₂ : ∑ c, μ (q c) * u (q c) * d (sc c) = ∑ c, μ c * u c * d (P.scen c.1 c.2) := by
      refine (sum_slot κ fun c => μ c * u c * d (P.scen c.1 c.2)).trans (sum_congr rfl fun c _ => ?_)
      split_ifs with hc
      · rfl
      · rw [hκμ c (le_antisymm (not_lt.mp hc) (hκ₀ c)), zero_mul]
    have t₃ : (Fintype.card ((s : A) × Fin (r s)) : ℝ) * (1 / H) ≤ ε := by
      rw [mul_one_div, div_le_iff₀ hHp]
      exact hcard.trans hs₂
    rw [t₂]
    linarith
  have hS₀ : 0 < (W - δ - ε) / (1 + ε) := div_pos (by linarith) hε₁
  obtain ⟨N, hN, Q, hQ⟩ := typed_groups (S := A) (r := r) (pos := pos) (k := k) (F := F) (n := n)
    (D := fun c => D (sc c)) (e := e) (d := fun c => d (sc c)) (ω := ω) (len := len) (h := ht)
    hF hF₀ hkp hn hν
    (fun s i j hij => by
      have := (used κ s).orderEmbOfFin rfl |>.strictMono hij
      exact this)
    (fun s i => hposF ⟨s, i⟩) (fun c => (hep c).le) (fun c => (h.d_pos _).le) hω₀ (fun c s => hlo₀ _ _)
    (fun c s => min_le_right _ _) (fun c => (he c).2.2)
    (fun c s => (hlo _ _ (hlen₁ c s) (hlenm c s)).2) hBp hmem hfill (hS₀.trans_le hsum)
  refine ⟨N, hN, Q, fun p hp => ?_⟩
  obtain ⟨c, v, hv, b, hb, hb'⟩ := hQ p hp
  refine ⟨sc c, v, hv, b, le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hb, hb'⟩
  · rw [le_div_iff₀ hBp]
    refine le_trans (le_of_eq ?_) hsum
    rw [hB]
    have := hHp.ne'
    field_simp
  · exact expected_nonneg hv hp.1

end Voting.Gen

#print axioms Voting.Gen.elect
