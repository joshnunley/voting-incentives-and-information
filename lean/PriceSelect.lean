import PriceModel

/-! # Choosing group sizes that spend the whole budget

At a minimizing mass of the uniform lottery the most profitable groups would cost exactly one
unit per candidate. The argument below avoids minimizers and derivatives. It takes the last
mass at which the groups cost more than the budget and switches ranks one at a time. -/

noncomputable section
namespace Voting

/-- Replace `c₂` by `c₁` one index at a time and stop just before the total exceeds `y`. -/
theorem switch {c₁ c₂ : ℕ → ℝ} {J : ℕ} {y X : ℝ} (h₂ : ∑ j ∈ Finset.Icc 1 J, c₂ j ≤ y)
    (h₁ : y < ∑ j ∈ Finset.Icc 1 J, c₁ j) (hX : ∀ j ∈ Finset.Icc 1 J, c₁ j - c₂ j ≤ X) :
    ∃ i, ∑ j ∈ Finset.Icc 1 J, (if j ≤ i then c₁ j else c₂ j) ≤ y ∧
      y - X ≤ ∑ j ∈ Finset.Icc 1 J, if j ≤ i then c₁ j else c₂ j := by
  classical
  let W : ℕ → ℝ := fun i => ∑ j ∈ Finset.Icc 1 J, if j ≤ i then c₁ j else c₂ j
  have h₀ : W 0 = ∑ j ∈ Finset.Icc 1 J, c₂ j := Finset.sum_congr rfl fun j hj => by
    rw [if_neg]; have := (Finset.mem_Icc.mp hj).1; omega
  have hJ : W J = ∑ j ∈ Finset.Icc 1 J, c₁ j := Finset.sum_congr rfl fun j hj => by
    rw [if_pos (Finset.mem_Icc.mp hj).2]
  have hex : ∃ i, y < W i := ⟨J, by rw [hJ]; exact h₁⟩
  have hi := Nat.find_spec hex
  have hmin := fun i => Nat.find_min hex (m := i)
  rcases hn : Nat.find hex with _ | i
  · rw [hn, h₀] at hi; exact absurd hi (not_lt.mpr h₂)
  rw [hn] at hi
  have hle : W i ≤ y := not_lt.mp (hmin i (by omega))
  have hstep : W (i + 1) - W i =
      ∑ j ∈ Finset.Icc 1 J, if j = i + 1 then c₁ j - c₂ j else 0 := by
    simp only [W]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i + 1
    · rw [if_pos h.le, if_neg (by omega), if_pos h]
    · by_cases h' : j ≤ i
      · rw [if_pos (by omega), if_pos h', if_neg h, sub_self]
      · rw [if_neg (by omega), if_neg h', if_neg h, sub_self]
  rw [Finset.sum_ite_eq'] at hstep
  refine ⟨i, hle, ?_⟩
  split_ifs at hstep with hmem
  · have := hX _ hmem
    have : y - X ≤ W i := by linarith
    exact this
  · linarith

section
variable {L : Type*} (m J : ℕ) (a : L → ℕ → ℝ) (t : L → ℝ)

/-- The highest price of a rank over all domains. -/
def topPrice (B : ℝ) (j : ℕ) : ℝ := ⨆ l, price m a t B l j

/-- Total probability used when the uniform lottery has mass `B` and ranks through `J` are paid. -/
def totalPrice (B : ℝ) : ℝ := B + ∑ j ∈ Finset.Icc 1 J, topPrice m a t B j

/-- At every rank some domain has the highest price. This always holds for finitely many. -/
def Attained : Prop := ∀ B, 0 < B → ∀ j, 1 ≤ j → ∃ l, ∀ l', price m a t B l' j ≤ price m a t B l j

variable {m J a t}

theorem attained_of_finite [Finite L] [Nonempty L] : Attained m a t :=
  fun _ _ _ _ => Finite.exists_max _

theorem Attained.top (h : Attained m a t) {B : ℝ} (hB : 0 < B) {j : ℕ} (hj : 1 ≤ j) :
    ∃ l, topPrice m a t B j = price m a t B l j ∧
      ∀ l', price m a t B l' j ≤ price m a t B l j := by
  obtain ⟨l, hl⟩ := h B hB j hj
  have : Nonempty L := ⟨l⟩
  exact ⟨l, le_antisymm (ciSup_le hl) (le_ciSup ⟨_, Set.forall_mem_range.mpr hl⟩ l), hl⟩

theorem Attained.le_top (h : Attained m a t) {B : ℝ} (hB : 0 < B) {j : ℕ} (hj : 1 ≤ j) (l : L) :
    price m a t B l j ≤ topPrice m a t B j := by
  obtain ⟨l', h₁, h₂⟩ := h.top hB hj
  exact h₁ ▸ h₂ l

theorem Attained.top_nonneg (h : Attained m a t) (hs : Scales a) {B : ℝ} (hB : 0 < B) {j : ℕ}
    (hj : 1 ≤ j) : 0 ≤ topPrice m a t B j := by
  obtain ⟨l, h₁, _⟩ := h.top hB hj
  exact h₁ ▸ price_nonneg hs hB l hj

theorem Attained.top_antitone (h : Attained m a t) (hs : Scales a) (hm : 0 < m) {B B' : ℝ}
    (hB : 0 < B) (hBB : B ≤ B') {j : ℕ} (hj : 1 ≤ j) :
    topPrice m a t B' j ≤ topPrice m a t B j := by
  obtain ⟨l, h₁, _⟩ := h.top (hB.trans_le hBB) hj
  exact h₁ ▸ (price_antitone hs hB hm l hj hBB).trans (h.le_top hB hj l)

/-- **Spending the budget.** There are groups, at most one for each rank through `J`, whose cost
stays within `y` and whose total target is almost the least total price. -/
theorem select (h : Attained m a t) (hs : Scales a) (hm : 0 < m) (hJ : 1 ≤ J) {T u y η : ℝ}
    (hu : 0 < u) (ht : ∀ l, 0 ≤ t l ∧ t l ≤ u) {l₀ : L} (hl₀ : t l₀ = u)
    (hT : ∀ B, 0 < B → T ≤ totalPrice m J a t B) (hy : 0 < y) (hym : y ≤ m) (hη : 0 < η) :
    ∃ (B : ℝ) (σ : ℕ → L) (k : ℕ → ℝ), 0 < B ∧ T ≤ 2 * (B + η) ∧
      (∀ B', 0 < B' → B * (y / m) ≤ totalPrice m J a t B') ∧
      (∀ j ∈ Finset.Icc 1 J, 0 ≤ k j ∧ k j ≤ m * u / (2 * B)) ∧
      ∑ j ∈ Finset.Icc 1 J, groupCost a (σ j) j (k j) ≤ y ∧
      T - η - B * (1 - y / m) - m * u ^ 2 / B ≤ ∑ j ∈ Finset.Icc 1 J, t (σ j) * k j := by
  classical
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hch : ∀ B : ℝ, ∀ j : ℕ, ∃ l, 0 < B → 1 ≤ j → topPrice m a t B j = price m a t B l j := by
    intro B j
    by_cases hc : 0 < B ∧ 1 ≤ j
    · obtain ⟨l, h₁, _⟩ := h.top hc.1 hc.2
      exact ⟨l, fun _ _ => h₁⟩
    · exact ⟨l₀, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hc⟩
  choose ℓ hℓ using hch
  let c : ℝ → ℕ → ℝ := fun B j => groupCost a (ℓ B j) j (groupSize m a t B (ℓ B j) j)
  let S : ℝ → ℝ := fun B => ∑ j ∈ Finset.Icc 1 J, c B j
  have hI : ∀ {j}, j ∈ Finset.Icc 1 J → 1 ≤ j := fun hj => (Finset.mem_Icc.mp hj).1
  have hc₀ : ∀ {B}, 0 < B → ∀ {j}, 1 ≤ j → 0 ≤ c B j := fun hB j hj =>
    groupCost_nonneg hs _ hj (groupSize_nonneg hs hB _ hj)
  have hcX : ∀ {B}, 0 < B → ∀ {j}, 1 ≤ j → c B j ≤ (m * u / B) ^ 2 := by
    intro B hB j hj
    refine (groupCost_le hs hB hm _ hj (ht _).1).trans ?_
    have := ht (ℓ B j)
    have h₁ : 0 ≤ m * t (ℓ B j) / B := div_nonneg (mul_nonneg hmr.le this.1) hB.le
    refine pow_le_pow_left₀ h₁ ?_ 2
    have := this.2
    gcongr
  -- the masses at which the best groups cost more than the budget
  let A : Set ℝ := {B | 0 < B ∧ y < S B}
  have hne : A.Nonempty := by
    refine ⟨m * u / (2 * (y + 1)), by positivity, ?_⟩
    set B := m * u / (2 * (y + 1)) with hBdef
    have hB : 0 < B := by positivity
    have h₁ : u ≤ t (ℓ B 1) := by
      have h₂ : price m a t B l₀ 1 ≤ price m a t B (ℓ B 1) 1 := by
        rw [← hℓ B 1 hB le_rfl]; exact h.le_top hB le_rfl l₀
      have h₃ : ∀ l, price m a t B l 1 = m / (4 * B) * t l ^ 2 := fun l => by
        unfold price rest₀
        rw [hs.one, Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero, max_eq_right (ht l).1,
          mul_one]
      rw [h₃, h₃, hl₀] at h₂
      have h₄ : (0:ℝ) < m / (4 * B) := by positivity
      exact le_of_sq_le_sq (le_of_mul_le_mul_left h₂ h₄) (ht _).1
    have h₂ : (y + 1) ^ 2 ≤ c B 1 := by
      have h₃ : groupSize m a t B (ℓ B 1) 1 = m * t (ℓ B 1) / (2 * B) := by
        unfold groupSize rest₀
        rw [hs.one, Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero, max_eq_right (ht _).1,
          mul_one]
      have h₄ : y + 1 ≤ groupSize m a t B (ℓ B 1) 1 := by
        rw [h₃, le_div_iff₀ (by positivity)]
        have : (y + 1) * (2 * B) = m * u := by rw [hBdef]; field_simp
        rw [this]
        gcongr
      have h₅ : c B 1 = groupSize m a t B (ℓ B 1) 1 ^ 2 := by
        simp only [c, groupCost, hs.one, Nat.cast_one]; ring
      rw [h₅]
      gcongr
    have h₃ : c B 1 ≤ S B := Finset.single_le_sum (f := c B) (fun j hj => hc₀ hB (hI hj))
      (Finset.mem_Icc.mpr ⟨le_rfl, hJ⟩)
    nlinarith
  have hbdd : BddAbove A := by
    refine ⟨J * (m * u) ^ 2 / y + 1, ?_⟩
    rintro B ⟨hB, hSB⟩
    by_contra hcon
    push Not at hcon
    have h₁ : S B ≤ J * (m * u / B) ^ 2 := by
      calc S B ≤ ∑ _j ∈ Finset.Icc 1 J, (m * u / B) ^ 2 :=
            Finset.sum_le_sum fun j hj => hcX hB (hI hj)
        _ = _ := by simp
    have h₀ : 0 ≤ J * (m * u) ^ 2 / y := by positivity
    have h₂ : J * (m * u) ^ 2 / y ≤ B ^ 2 := by nlinarith
    have h₃ : J * (m * u / B) ^ 2 ≤ y := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hy] at h₂
      linarith
    linarith
  obtain ⟨B₁, ⟨hB₁, hS₁⟩, hsup⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup A) hη)
  set B₂ := B₁ + η with hB₂'
  have hB₂ : 0 < B₂ := by positivity
  have hS₂ : S B₂ ≤ y := by
    by_contra hcon
    have := le_csSup hbdd (show B₂ ∈ A from ⟨hB₂, not_le.mp hcon⟩)
    linarith
  obtain ⟨i, hi₁, hi₂⟩ := switch (c₁ := c B₁) (c₂ := c B₂) hS₂ hS₁ (X := (m * u / B₁) ^ 2)
    fun j hj => by have := hcX hB₁ (hI hj); have := hc₀ hB₂ (hI hj); linarith
  let β : ℕ → ℝ := fun j => if j ≤ i then B₁ else B₂
  have hβ : ∀ j, B₁ ≤ β j ∧ β j ≤ B₂ := fun j => by
    simp only [β]; split_ifs <;> constructor <;> linarith
  have hcost : ∀ j, c (β j) j = if j ≤ i then c B₁ j else c B₂ j := fun j => by
    simp only [β]; split_ifs <;> rfl
  have hβp : ∀ j, 0 < β j := fun j => hB₁.trans_le (hβ j).1
  refine ⟨B₁, fun j => ℓ (β j) j, fun j => groupSize m a t (β j) (ℓ (β j) j) j, hB₁, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine (hT B₂ hB₂).trans ?_
    have : ∑ j ∈ Finset.Icc 1 J, topPrice m a t B₂ j ≤ B₂ / m * S B₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hℓ B₂ j hB₂ (hI hj)]
      exact price_le_cost hs hB₂ hm _ (hI hj)
    have h₂ : B₂ / m * S B₂ ≤ B₂ := by
      calc _ ≤ B₂ / m * m := by gcongr; exact hS₂.trans hym
        _ = _ := by field_simp
    unfold totalPrice
    linarith
  · intro B' hB'
    have hy₁ : y / m ≤ 1 := (div_le_one hmr).mpr hym
    have hy₀ : 0 ≤ y / m := by positivity
    have hpos : 0 ≤ ∑ j ∈ Finset.Icc 1 J, topPrice m a t B' j :=
      Finset.sum_nonneg fun j hj => h.top_nonneg hs hB' (hI hj)
    unfold totalPrice
    rcases le_total B₁ B' with hle | hle
    · nlinarith
    · have h₁ : (B₁ - B') / m * S B₁ ≤ ∑ j ∈ Finset.Icc 1 J, topPrice m a t B' j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have h₂ := gain_le_price (t := t) hs hB' hm (ℓ B₁ j) (hI hj)
          (groupSize_nonneg (m := m) (t := t) hs hB₁ (ℓ B₁ j) (hI hj))
        have h₃ := price_eq_gain (t := t) hs hB₁ hm (ℓ B₁ j) (hI hj)
        have h₄ := price_nonneg (m := m) (t := t) hs hB₁ (ℓ B₁ j) (hI hj)
        have h₅ := h.le_top hB' (hI hj) (ℓ B₁ j)
        have h₆ : (B₁ - B') / m * c B₁ j = B₁ / m * c B₁ j - B' / m * c B₁ j := by ring
        rw [h₆]
        simp only [c]
        linarith
      have h₂ : (B₁ - B') / m * y ≤ (B₁ - B') / m * S B₁ :=
        mul_le_mul_of_nonneg_left hS₁.le (div_nonneg (sub_nonneg.mpr hle) hmr.le)
      have h₃ : (B₁ - B') / m * y = (B₁ - B') * (y / m) := by ring
      nlinarith
  · intro j hj
    refine ⟨groupSize_nonneg hs (hβp j) _ (hI hj),
      (groupSize_le hs (hβp j) hm _ (hI hj) (ht _).1).trans ?_⟩
    have h₁ := (ht (ℓ (β j) j)).2
    have h₂ := (hβ j).1
    gcongr
  · exact (Finset.sum_congr rfl fun j _ => hcost j).trans_le hi₁
  · have h₁ : ∑ j ∈ Finset.Icc 1 J, (topPrice m a t B₂ j + B₁ / m * c (β j) j) ≤
        ∑ j ∈ Finset.Icc 1 J, t (ℓ (β j) j) * groupSize m a t (β j) (ℓ (β j) j) j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h₂ := price_eq_gain (t := t) hs (hβp j) hm (ℓ (β j) j) (hI hj)
      have h₃ := h.top_antitone hs hm (hβp j) (hβ j).2 (hI hj)
      rw [hℓ (β j) j (hβp j) (hI hj)] at h₃
      have h₄ : B₁ / m * c (β j) j ≤ β j / m * c (β j) j :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hβ j).1 hmr.le)
          (hc₀ (hβp j) (hI hj))
      simp only [c] at h₄ ⊢
      linarith
    refine le_trans ?_ h₁
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun j _ => hcost j]
    have h₂ := hT B₂ hB₂
    unfold totalPrice at h₂
    have h₃ : B₁ / m * (y - (m * u / B₁) ^ 2) ≤
        B₁ / m * ∑ j ∈ Finset.Icc 1 J, if j ≤ i then c B₁ j else c B₂ j :=
      mul_le_mul_of_nonneg_left hi₂ (by positivity)
    have h₄ : B₁ / m * (y - (m * u / B₁) ^ 2) = B₁ * (y / m) - m * u ^ 2 / B₁ := by
      field_simp
    linarith

end
end Voting
