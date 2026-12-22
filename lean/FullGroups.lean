import FullElection

/-! # Candidate groups (Lemma 5)

Position `i < r` has its own group of `k i` candidates and `f` further candidates form
a pool. A voter is a choice of one member from each group. The ballot lists the chosen
members in order, then the pool, then everybody else. -/

noncomputable section
namespace Voting
variable {m : ℕ}

/-- The domain contains the indicator of every `s`-element set, scaled to height `h`. -/
def Flat (D : Domain m) (s : ℕ) (h : ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.card = s → (fun a => if a ∈ S then h else 0) ∈ D

section
variable {r : ℕ} (k : Fin r → ℕ) (f : ℕ)

abbrev Member := (i : Fin r) × Fin (k i)
abbrev Name := Member k ⊕ Fin f
abbrev Choice := (i : Fin r) → Fin (k i)

/-- Listing order of a voter. -/
def groupKey (t : Choice k) : Name k f → ℕ
  | .inl a => if t a.1 = a.2 then a.1 else r + f + Fintype.equivFin (Member k) a
  | .inr z => r + z

theorem groupKey_injective (t : Choice k) : Function.Injective (groupKey k f t) := by
  rintro (a | y) (b | z) h
  · simp only [groupKey] at h
    split_ifs at h with h₁ h₂ h₂
    · have : a.1 = b.1 := Fin.ext h
      obtain ⟨i, c⟩ := a; obtain ⟨j, d⟩ := b
      simp only at this h₁ h₂; subst this; rw [← h₁, ← h₂]
    · have := a.1.isLt; omega
    · have := b.1.isLt; omega
    · exact congrArg _ ((Fintype.equivFin (Member k)).injective (Fin.ext (by omega)))
  · simp only [groupKey] at h
    split_ifs at h
    · have := a.1.isLt; omega
    · have := z.isLt; omega
  · simp only [groupKey] at h
    split_ifs at h
    · have := b.1.isLt; omega
    · have := y.isLt; omega
  · simp only [groupKey] at h
    exact congrArg _ (Fin.ext (by omega))

/-- Names within the first `j+1` displayed positions. -/
def early (t : Choice k) (j : Fin r) : Name k f → Prop
  | .inl a => t a.1 = a.2 ∧ a.1 ≤ j
  | .inr _ => False

/-- Displayed names together with the pool. -/
def front (t : Choice k) : Name k f → Prop
  | .inl a => t a.1 = a.2
  | .inr _ => True

open Classical in
/-- Utility used by voter `t` in the comparison for the member `c`. -/
def groupUtil (e : Fin r → ℝ) (c : Member k) (t : Choice k) (a : Name k f) : ℝ :=
  if t c.1 = c.2 then (if early k f t c.1 a then e c.1 else 0)
  else if front k f t a then 1 / (f + r : ℝ) else 0

variable {k f}

theorem early_iff (t : Choice k) (j : Fin r) (a : Name k f) :
    early k f t j a ↔ groupKey k f t a ≤ j := by
  rcases a with a | z
  · simp only [early, groupKey]
    have := j.isLt
    split_ifs with h
    · simp only [h, true_and]; exact Fin.le_def
    · simp only [h, false_and, false_iff]; omega
  · simp only [early, groupKey, false_iff]
    have := j.isLt; omega

theorem front_iff (t : Choice k) (a : Name k f) :
    front k f t a ↔ groupKey k f t a < r + f := by
  rcases a with a | z
  · simp only [front, groupKey]
    split_ifs with h
    · have := a.1.isLt; simp only [h, true_iff]; omega
    · simp only [h, false_iff]; omega
  · simp only [front, groupKey, true_iff]
    have := z.isLt; omega

open Classical in
theorem card_early (t : Choice k) (j : Fin r) :
    (Finset.univ.filter (early k f t j)).card = j + 1 := by
  have h : Finset.univ.filter (early k f t j) =
      (Finset.Iic j).image fun i : Fin r => (Sum.inl ⟨i, t i⟩ : Name k f) := by
    ext a
    rcases a with ⟨i, c⟩ | z
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, early, Finset.mem_image,
        Finset.mem_Iic]
      constructor
      · rintro ⟨h₁, h₂⟩
        subst h₁
        exact ⟨i, h₂, rfl⟩
      · rintro ⟨l, hl, h₃⟩
        simp only [Sum.inl.injEq, Sigma.mk.injEq] at h₃
        obtain ⟨rfl, h₄⟩ := h₃
        exact ⟨eq_of_heq h₄, hl⟩
    · simp [early]
  have hi : Function.Injective fun i : Fin r => (Sum.inl ⟨i, t i⟩ : Name k f) := by
    intro i l h
    simp only [Sum.inl.injEq, Sigma.mk.injEq] at h
    exact h.1
  rw [h, Finset.card_image_of_injective _ hi, Fin.card_Iic]

open Classical in
theorem card_front (t : Choice k) : (Finset.univ.filter (front k f t)).card = f + r := by
  have h : Finset.univ.filter (front k f t) =
      (Finset.univ.image fun i : Fin r => (Sum.inl ⟨i, t i⟩ : Name k f)) ∪
        Finset.univ.image fun z : Fin f => (Sum.inr z : Name k f) := by
    ext a
    rcases a with ⟨i, c⟩ | z
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, front, Finset.mem_union,
        Finset.mem_image, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro rfl; exact ⟨i, rfl⟩
      · rintro ⟨l, hl⟩
        cases hl; rfl
    · simp [front]
  rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_fin, Finset.card_fin, add_comm]
  · exact Sum.inr_injective
  · intro i j h
    simp only [Sum.inl.injEq, Sigma.mk.injEq] at h
    exact h.1
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨z, h⟩
    cases h

/-- Each member is chosen by the same fraction of the voters. -/
theorem card_choice (i : Fin r) (c : Fin (k i)) :
    (Finset.univ.filter fun t : Choice k => t i = c).card * k i = Fintype.card (Choice k) := by
  classical
  have h := Fintype.card_filter_piFinset_eq_of_mem (fun j => (Finset.univ : Finset (Fin (k j)))) i
    (Finset.mem_univ c)
  rw [Fintype.piFinset_univ] at h
  rw [h, Fintype.card_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp

open Classical in
/-- Weighted utility collected on a single ballot over all comparisons. -/
theorem ballot_sum (e x : Fin r → ℝ) (t : Choice k) (a : Name k f) :
    ∑ c : Member k, x c.1 * groupUtil k f e c t a =
      ∑ j, x j * (if early k f t j a then e j else 0) +
        (if front k f t a then (∑ j, x j * (k j - 1)) / (f + r) else 0) := by
  have hs : (if front k f t a then (∑ j, x j * ((k j : ℝ) - 1)) / (f + r) else 0) =
      ∑ j, if front k f t a then x j * ((k j : ℝ) - 1) / (f + r) else 0 := by
    split
    · rw [Finset.sum_div]
    · simp
  rw [hs, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (t j))]
  have h : ∀ c ∈ Finset.univ.erase (t j), x j * groupUtil k f e ⟨j, c⟩ t a =
      x j * (if front k f t a then 1 / (f + r : ℝ) else 0) := by
    intro c hc
    rw [groupUtil, if_neg (Ne.symm (Finset.ne_of_mem_erase hc))]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin, nsmul_eq_mul]
  have hk : 1 ≤ k j := Fin.pos (t j)
  rw [Nat.cast_sub hk, Nat.cast_one]
  congr 1
  · simp [groupUtil]
  · split <;> ring

end

/-- **Lemma 5 (candidate groups).** Let `x` be weights on `r` positions, `e` prefix
heights, `d` targets and `σ > 0`. Take groups with `k i ≥ 1 + σ ∑_{j ≥ i} e j x j` and a
pool of `f` names, so that all names together number `m`. If the pool is large enough,
there is one profile on which every lottery `p` leaves some position `j`, utilities in
the domain `D j` and a candidate `a` with `d j w_a ≥ σ (∑ d j e j x j) w(p)` and `w_a > 0`. -/
theorem candidate_groups {r f : ℕ} {k : Fin r → ℕ} (hm : ∑ i, k i + f = m)
    {D : Fin r → Domain m} {e d x : Fin r → ℝ} (he : ∀ j, 0 ≤ e j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ j, 0 ≤ x j) (hD : ∀ j, Flat (D j) (j + 1) (e j))
    (hD' : ∀ j, Flat (D j) (f + r) (1 / (f + r : ℝ))) {σ : ℝ} (hσ : 0 < σ)
    (hk : ∀ i, 1 + σ * ∑ j with i ≤ j, e j * x j ≤ k i)
    (hsize : σ * ∑ j, x j * (k j - 1) ≤ f + r) (hS : 0 < ∑ j, d j * e j * x j) :
    ∃ (n : ℕ) (_ : 0 < n) (P : Profile n m), ∀ p : Fin m → ℝ, Lottery p →
      ∃ j, ∃ u : Fin n → Util m, Admissible (D j) P u ∧ ∃ a,
        σ * (∑ j, d j * e j * x j) * expected p u ≤ d j * welfare u a ∧ 0 < welfare u a := by
  classical
  have hk1 : ∀ i, 0 < k i := fun i => by
    have h₁ : (0:ℝ) ≤ σ * ∑ j with i ≤ j, e j * x j :=
      mul_nonneg hσ.le (Finset.sum_nonneg fun j _ => mul_nonneg (he j) (hx j))
    have : (0:ℝ) < k i := by linarith [hk i]
    exact_mod_cast this
  have : ∀ i, Nonempty (Fin (k i)) := fun i => ⟨⟨0, hk1 i⟩⟩
  have hfr : (0:ℝ) < f + r := by
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · simp at hS
      · exact h
    positivity
  have hcard : Fintype.card (Name k f) = m := by simp [Name, Member, hm]
  let E : Name k f ≃ Fin m := Fintype.equivFinOfCardEq hcard
  obtain ⟨n, hn, P, hnN, hP⟩ := profile_of_keys E (groupKey k f) (groupKey_injective k f)
  set N : ℝ := (Fintype.card (Choice k) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  refine ⟨n, hn, P, fun p hp => ?_⟩
  let W : Member k → Name k f → ℝ := fun c a => ∑ t, groupUtil k f e c t a
  have hU0 : ∀ c t a, 0 ≤ groupUtil k f e c t a := by
    intro c t a
    unfold groupUtil
    split_ifs
    · exact he _
    · exact le_rfl
    · positivity
    · exact le_rfl
  -- the rival's own welfare
  have hrival : ∀ c : Member k, W c (.inl c) = N / k c.1 * e c.1 := by
    intro c
    have h₁ : ∀ t : Choice k, groupUtil k f e c t (.inl c) = if t c.1 = c.2 then e c.1 else 0 := by
      intro t
      by_cases h : t c.1 = c.2 <;> simp [groupUtil, early, front, h]
    simp only [W, h₁]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h₂ := card_choice (k := k) c.1 c.2
    have h₃ : ((Finset.univ.filter fun t : Choice k => t c.1 = c.2).card : ℝ) * k c.1 = N := by
      rw [hN]; exact_mod_cast h₂
    rw [← h₃, mul_div_cancel_right₀ _ (by exact_mod_cast (hk1 c.1).ne')]
  -- every column is at most N/σ
  have hpool : (∑ j, x j * (k j - 1)) / (f + r) ≤ 1 / σ := by
    rw [div_le_div_iff₀ hfr hσ]; linarith
  have hcol : ∀ a, ∑ c : Member k, x c.1 * W c a ≤ N / σ := by
    intro a
    have h₁ : ∑ c : Member k, x c.1 * W c a =
        ∑ t, ∑ c : Member k, x c.1 * groupUtil k f e c t a := by
      simp only [W, Finset.mul_sum]; exact Finset.sum_comm
    rw [h₁]
    simp only [ballot_sum]
    rcases a with ⟨i, c⟩ | z
    · have h₂ : ∀ t : Choice k, (∑ j, x j * (if early k f t j (.inl ⟨i, c⟩) then e j else 0) +
          (if front k f t (.inl ⟨i, c⟩) then (∑ j, x j * (k j - 1)) / (f + r) else 0)) =
          if t i = c then (∑ j with i ≤ j, e j * x j) + (∑ j, x j * (k j - 1)) / (f + r) else 0 := by
        intro t
        by_cases h : t i = c
        · simp only [early, front, h, true_and, if_true]
          rw [Finset.sum_filter]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by split <;> ring
        · simp [early, front, h]
      simp only [h₂]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h₃ : ((Finset.univ.filter fun t : Choice k => t i = c).card : ℝ) * k i = N := by
        rw [hN]; exact_mod_cast card_choice (k := k) i c
      have h₄ : (∑ j with i ≤ j, e j * x j) + (∑ j, x j * (k j - 1)) / (f + r) ≤ k i / σ := by
        rw [le_div_iff₀ hσ]
        have := mul_le_mul_of_nonneg_right hpool hσ.le
        rw [one_div, inv_mul_cancel₀ hσ.ne'] at this
        linarith [hk i]
      refine (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [← mul_div_assoc, h₃]
    · have h₂ : ∀ t : Choice k, (∑ j, x j * (if early k f t j (.inr z) then e j else 0) +
          (if front k f t (.inr z) then (∑ j, x j * (k j - 1)) / (f + r) else 0)) =
          (∑ j, x j * (k j - 1)) / (f + r) := by
        intro t
        have h₃ : ∀ j, ¬ early k f t j (.inr z) := fun _ h => h
        rw [if_pos (show front k f t (.inr z) from trivial)]
        simp [h₃]
      simp only [h₂, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      refine (mul_le_mul_of_nonneg_left hpool hNpos.le).trans (le_of_eq ?_)
      rw [mul_one_div]
  -- pull back the lottery and compare
  have hq : ∑ a, p (E a) = 1 := by rw [Equiv.sum_comp E p]; exact hp.2
  have hr : ∑ c : Member k, x c.1 * (d c.1 * W c (.inl c)) = N * ∑ j, d j * e j * x j := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hrival, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k j : ℝ) ≠ 0 := by exact_mod_cast (hk1 j).ne'
    field_simp
  obtain ⟨c, hωc, hrc, hc⟩ := exists_comparison (q := fun a => p (E a)) (fun a => hp.1 _) hq
    (ω := fun c : Member k => x c.1) (fun c => hx _)
    (W := W) (fun c a => Finset.sum_nonneg fun t _ => hU0 c t a)
    (r := fun c => d c.1 * W c (.inl c)) (B := N / σ) (mul_pos hNpos hS) (div_pos hNpos hσ)
    hcol hr (fun c => mul_nonneg (hd _) (Finset.sum_nonneg fun t _ => hU0 c t _))
  obtain ⟨w, hw, hwel⟩ := hP (D c.1) (groupUtil k f e c) (by
      intro t
      by_cases h : t c.1 = c.2
      · have := hD c.1 ((Finset.univ.filter (early k f t c.1)).map E.toEmbedding)
          (by rw [Finset.card_map, card_early])
        refine (congrArg (· ∈ D c.1) (funext fun a => ?_)).mp this
        simp [groupUtil, h, Finset.mem_map_equiv]
      · have := hD' c.1 ((Finset.univ.filter (front k f t)).map E.toEmbedding)
          (by rw [Finset.card_map, card_front])
        refine (congrArg (· ∈ D c.1) (funext fun a => ?_)).mp this
        simp [groupUtil, h, Finset.mem_map_equiv]) (hU0 c) (by
      intro t a b hab
      by_cases h : t c.1 = c.2
      · simp only [groupUtil, h, if_true, early_iff]
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact absurd (hab.trans h₁) h₂
        · exact he _
        · exact le_rfl
      · simp only [groupUtil, h, if_false, front_iff]
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact absurd (hab.trans_lt h₁) h₂
        · positivity
        · exact le_rfl)
  refine ⟨c.1, w, hw, E (.inl c), ?_, ?_⟩
  · have hexp : expected p w = (∑ a, p (E a) * W c a) / N := by
      unfold expected
      rw [← Equiv.sum_comp E, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by rw [hwel, mul_div_assoc]
    rw [hexp, hwel, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hc) hNpos.le
    field_simp
  · rw [hwel]
    refine div_pos ?_ hNpos
    exact pos_of_mul_pos_right (lt_of_lt_of_eq hrc rfl) (hd _)

end Voting
#print axioms Voting.candidate_groups
