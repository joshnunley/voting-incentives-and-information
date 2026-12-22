import TableModel
import PriceSmall

/-! # Fixed rank scores

A fixed nonincreasing list of rank scores and a uniform lottery give a strategyproof rule that
sees only the position matrix. With the prices as scores it pays for every target. -/

noncomputable section
open Filter Topology
namespace Voting
variable {m : ℕ}

/-- No voter gains by a misreport, for utilities in `D` consistent with the true ranking. -/
def Truthful (f : Rule m) (D : Domain m) : Prop :=
  ∀ n (P : Profile n m) (i : Fin n) (p : Ballot m) (u : Util m), u ∈ D → Consistent (P i) u →
    ∑ x, f n (Function.update P i p) x * u x ≤ ∑ x, f n P x * u x

/-- Give the name at position `j` of a random ballot probability proportional to `w j`, and
share probability proportional to `b` among all candidates. -/
def scoreRule (w : Fin m → ℝ) (b : ℝ) : Rule m := fun n P x =>
  if n = 0 then (m:ℝ)⁻¹ else (b / m + (∑ i, w (P i x)) / n) / (b + ∑ j, w j)

/-- Fixed nonincreasing rank scores mixed with a uniform lottery. -/
def ScoreRule (f : Rule m) : Prop :=
  ∃ (w : Fin m → ℝ) (b : ℝ), (∀ j, 0 ≤ w j) ∧ Antitone w ∧ 0 ≤ b ∧ 0 < b + ∑ j, w j ∧
    f = scoreRule w b

theorem ScoreRule.valid [NeZero m] {f : Rule m} (h : ScoreRule f) : f.Valid := by
  obtain ⟨w, b, hw, _, hb, hM, rfl⟩ := h
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  intro n P
  unfold scoreRule
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [hn, if_true]
    exact ⟨fun _ => by positivity, by simp [hm.ne']⟩
  · simp only [hn.ne', if_false]
    have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨fun x => ?_, ?_⟩
    · have : 0 ≤ ∑ i, w (P i x) := Finset.sum_nonneg fun _ _ => hw _
      positivity
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div Finset.univ (fun x => ∑ i, w (P i x)),
        Finset.sum_comm (f := fun x i => w (P i x))]
      have : ∀ i, ∑ x, w (P i x) = ∑ j, w j := fun i => Equiv.sum_comp (P i) w
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_one_iff_eq hM.ne']
      field_simp

theorem ScoreRule.position {f : Rule m} (h : ScoreRule f) : PositionRule f := by
  obtain ⟨w, b, _, _, _, _, rfl⟩ := h
  intro n P Q hPQ
  funext x
  have key : ∀ R : Profile n m, ∑ i, w (R i x) = ∑ j, w j * (positions R x j : ℝ) := by
    intro R
    simp only [positions, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  simp only [scoreRule, key, hPQ]

theorem ScoreRule.truthful {f : Rule m} (h : ScoreRule f) : Truthful f Set.univ := by
  classical
  obtain ⟨w, b, _, hw, _, hM, rfl⟩ := h
  intro n P i p u _ hu
  have hn : n ≠ 0 := fun h => by subst h; exact i.elim0
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have key : ∀ Q : Profile n m, ∑ x, scoreRule w b n Q x * u x =
      (b / m * ∑ x, u x + (∑ j, ∑ x, w (Q j x) * u x) / n) / (b + ∑ j, w j) := by
    intro Q
    simp only [scoreRule, hn, if_false]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    ring
  rw [key, key]
  refine div_le_div_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hnr.le)) hM.le
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    have hmono : Monovary (fun x => w (P j x)) u := by
      intro x y hxy
      refine hw (le_of_lt (lt_of_not_ge fun h => ?_))
      exact absurd (hu.2 x y h) (not_le.mpr hxy)
    have h₁ := hmono.sum_comp_perm_mul_le_sum_mul (σ := p.trans (P j).symm)
    simpa using h₁
  · rw [Function.update_of_ne hj]

/-- The two facts about a domain that the scores use: a cap on the value at each rank, and a
lower bound on the total utility of a ballot that values a low rank. -/
structure Ranked (D : Domain m) (a : ℕ → ℝ) : Prop where
  cap : ∀ p u, u ∈ D → Consistent p u → ∀ x, u x * a (p x + 1) ≤ 1
  total : ∀ p u, u ∈ D → Consistent p u → ∀ x,
    1 + (((p x : ℕ) + 1 : ℕ) - a (p x + 1)) * u x ≤ ∑ y, u y

/-- A rule collects at least `1 / c` of any credited part `v` of a candidate's welfare, when the
credit satisfies the same two bounds on every ballot. -/
def Pays (f : Rule m) (a : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (P : Profile n m) (u : Fin n → Util m), Admissible Set.univ P u →
    ∀ (x : Fin m) (v : Fin n → ℝ), (∀ i, 0 ≤ v i ∧ v i ≤ u i x ∧ v i * a (P i x + 1) ≤ 1 ∧
      1 + (((P i x : ℕ) + 1 : ℕ) - a (P i x + 1)) * v i ≤ ∑ y, u i y) →
        (∑ i, v i) / n ≤ c * expected (f n P) u

/-- The same when every voter has her own index, with one common target. A guarantee `C / c` holds
for every candidate and every choice of indices with target `c`. -/
def PaysEach {L : Type*} (f : Rule m) (a : L → ℕ → ℝ) (t : L → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (P : Profile n m) (u : Fin n → Util m), Admissible Set.univ P u →
    ∀ (x : Fin m) (v : Fin n → ℝ) (l : Fin n → L) (c : ℝ), 0 < c → (∀ i, t (l i) = c) →
      (∀ i, 0 ≤ v i ∧ v i ≤ u i x ∧ v i * a (l i) (P i x + 1) ≤ 1 ∧
        1 + (((P i x : ℕ) + 1 : ℕ) - a (l i) (P i x + 1)) * v i ≤ ∑ y, u i y) →
          (∑ i, v i) / n ≤ C / c * expected (f n P) u

theorem PaysEach.pays {L : Type*} {f : Rule m} {a : L → ℕ → ℝ} {t : L → ℝ} {C : ℝ}
    (h : PaysEach f a t C) {l : L} (hl : 0 < t l) : Pays f (a l) (C / t l) :=
  fun n hn P u hu x v hv => h n hn P u hu x v (fun _ => l) _ hl (fun _ => rfl) hv

theorem PaysEach.mono {L : Type*} {f : Rule m} (hf : f.Valid) {a : L → ℕ → ℝ} {t : L → ℝ} {C C' : ℝ}
    (h : PaysEach f a t C) (hC : C ≤ C') : PaysEach f a t C' := fun n hn P u hu x v l c hc hl hv =>
  (h n hn P u hu x v l c hc hl hv).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC hc.le) (expected_nonneg hu (hf n P).1))

theorem Pays.meets {f : Rule m} {a : ℕ → ℝ} {c : ℝ} (h : Pays f a c) {D : Domain m}
    (hD : Ranked D a) : Meets f D c := fun n hn P u hu x =>
  h n hn P u (fun i => ⟨trivial, (hu i).2⟩) x (fun i => u i x) fun i =>
    ⟨(hu i).2.1 x, le_rfl, hD.cap _ _ (hu i).1 (hu i).2 x, hD.total _ _ (hu i).1 (hu i).2 x⟩

theorem Pays.mono {f : Rule m} (hf : f.Valid) {a : ℕ → ℝ} {c c' : ℝ} (h : Pays f a c)
    (hc : c ≤ c') : Pays f a c' := fun n hn P u hu x v hv =>
  (h n hn P u hu x v hv).trans (mul_le_mul_of_nonneg_right hc (expected_nonneg hu (hf n P).1))

/-- One ballot pays for its share of a target, once the baseline is shared by utility. -/
theorem ballot_pays {B M t v z a e w x₀ s : ℝ} (hB : 0 < B) (hM : 0 < M) (hz : 0 < z)
    (ha : 0 < a) (hv : 0 ≤ v) (hva : v * a ≤ 1) (hx : t - B * e / M ≤ x₀)
    (hw : M / (4 * B * a) * x₀ ^ 2 ≤ w) (hs : 1 + e * v ≤ s) :
    t * v + B / M * (1 - v / z) ≤ B / M * s + w * z := by
  have h₁ : B / M * (1 + e * v) ≤ B / M * s := mul_le_mul_of_nonneg_left hs (by positivity)
  have h₂ : M / (4 * B) * x₀ ^ 2 * z * v ≤ w * z := by
    have h₃ : v ≤ 1 / a := by rwa [le_div_iff₀ ha]
    calc M / (4 * B) * x₀ ^ 2 * z * v ≤ M / (4 * B) * x₀ ^ 2 * z * (1 / a) := by gcongr
      _ = M / (4 * B * a) * x₀ ^ 2 * z := by field_simp
      _ ≤ _ := by gcongr
  have h₄ : (t - B * e / M) * v ≤ x₀ * v := mul_le_mul_of_nonneg_right hx hv
  have h₅ : 0 ≤ v * (M * z / B * (B / (M * z) - x₀ / 2) ^ 2) := by positivity
  have h₆ : v * (M * z / B * (B / (M * z) - x₀ / 2) ^ 2) =
      B / M * (v / z) - x₀ * v + M / (4 * B) * x₀ ^ 2 * z * v := by field_simp; ring
  have h₇ : B / M * (1 + e * v) = B / M + B * e / M * v := by ring
  have h₈ : B / M * (1 - v / z) = B / M - B / M * (v / z) := by ring
  rw [h₇] at h₁
  rw [h₆] at h₅
  rw [h₈]
  linarith

section
variable {L : Type*} {a : L → ℕ → ℝ} {t : L → ℝ}

/-- The prices as rank scores. -/
def priceScores (m : ℕ) (a : L → ℕ → ℝ) (t : L → ℝ) (B : ℝ) (j : Fin m) : ℝ :=
  if (j:ℕ) + 1 ≤ Nat.sqrt m then topPrice m a t B (j + 1) else 0

theorem price_rank_antitone (hs : Scales a) (hm : 0 < m) {B : ℝ} (hB : 0 < B) (l : L) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : price m a t B l j ≤ price m a t B l i := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ := hs.pos l hi
  have h₂ := hs.mono' l hi hij
  have h₃ := hs.step' l hi hij
  have h₄ := rest₀_nonneg (m := m) (a := a) (t := t) B l j
  have h₅ : rest₀ m a t B l j ≤ rest₀ m a t B l i := by
    unfold rest₀
    refine max_le_max le_rfl (sub_le_sub_left ?_ _)
    gcongr
  unfold price
  gcongr

theorem topPrice_rank_antitone (h : Attained m a t) (hs : Scales a) (hm : 0 < m) {B : ℝ}
    (hB : 0 < B) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    topPrice m a t B j ≤ topPrice m a t B i := by
  obtain ⟨l, h₁, _⟩ := h.top hB (hi.trans hij)
  exact h₁ ▸ (price_rank_antitone hs hm hB l hi hij).trans (h.le_top hB hi l)

theorem priceScores_nonneg (h : Attained m a t) (hs : Scales a) {B : ℝ} (hB : 0 < B)
    (j : Fin m) : 0 ≤ priceScores m a t B j := by
  unfold priceScores
  split_ifs
  · exact h.top_nonneg hs hB (Nat.succ_pos _)
  · exact le_rfl

theorem priceScores_antitone (h : Attained m a t) (hs : Scales a) (hm : 0 < m) {B : ℝ}
    (hB : 0 < B) : Antitone (priceScores m a t B) := by
  intro i j hij
  have hij' : (i:ℕ) ≤ j := hij
  unfold priceScores
  split_ifs with h₁ h₂ h₂
  · exact topPrice_rank_antitone h hs hm hB (Nat.succ_pos _) (by omega)
  · omega
  · exact h.top_nonneg hs hB (Nat.succ_pos _)
  · exact le_rfl

theorem priceScores_sum {B : ℝ} : ∑ j, priceScores m a t B j =
    ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), topPrice m a t B j := by
  have hJ : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
  unfold priceScores
  rw [Fin.sum_univ_eq_sum_range fun j => if j + 1 ≤ Nat.sqrt m then topPrice m a t B (j + 1) else 0,
    ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun j _ => j - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] <;> intro j hj
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_add_cancel hj.1]

/-- **The scores pay for every target.** -/
theorem score_pays (h : Attained m a t) (hs : Scales a) (hm : 0 < m)
    {u₀ : ℝ} (hu₀ : ∀ l, t l ≤ u₀)
    (hu : 0 ≤ u₀) {B : ℝ} (hB : 0 < B) :
    PaysEach (scoreRule (priceScores m a t B) (B + √m * u₀)) a t
      (totalPrice m (Nat.sqrt m) a t B + √m * u₀) := by
  intro n hn P u hadm x v l c hc hl hcredit
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  set b := B + √m * u₀ with hb
  have hbB : B ≤ b := le_add_of_nonneg_right (by positivity)
  set w := priceScores m a t B with hw
  have hw₀ : ∀ j, 0 ≤ w j := priceScores_nonneg h hs hB
  have hM : totalPrice m (Nat.sqrt m) a t B + √m * u₀ = b + ∑ j, w j := by
    rw [hw, priceScores_sum, totalPrice, hb]; ring
  have hMpos : 0 < b + ∑ j, w j := by
    have : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw₀ j
    linarith
  rw [hM]
  set z := (∑ i, v i) / n with hz
  have hz₀ : 0 ≤ z := div_nonneg (Finset.sum_nonneg fun i _ => (hcredit i).1) hnr.le
  have hzx : z ≤ welfare u x :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hcredit i).2.1) hnr.le
  have hW : ∀ y, 0 ≤ welfare u y := welfare_nonneg hadm
  -- the lottery collects at least the baseline and the rival's own scores
  have h₁ : b / m * ∑ y, welfare u y + (∑ i, w (P i x)) / n * z ≤
      (b + ∑ j, w j) * expected (scoreRule w b n P) u := by
    have h₂ : (b + ∑ j, w j) * expected (scoreRule w b n P) u =
        ∑ y, (b / m * welfare u y + (∑ i, w (P i y)) / n * welfare u y) := by
      unfold expected
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [scoreRule, hn.ne', if_false]
      field_simp
    rw [h₂, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left hzx
      (div_nonneg (Finset.sum_nonneg fun _ _ => hw₀ _) hnr.le)) ?_)
    exact Finset.single_le_sum (f := fun y => (∑ i, w (P i y)) / n * welfare u y)
      (fun y _ => mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hw₀ _) hnr.le) (hW y))
      (Finset.mem_univ x)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  refine le_trans ?_ h₁
  rcases hz₀.eq_or_lt with h₀ | hzpos
  · have h₃ : 0 ≤ ∑ y, welfare u y := Finset.sum_nonneg fun y _ => hW y
    change z * c ≤ _
    rw [← h₀, zero_mul, mul_zero, add_zero]
    have : 0 ≤ b := hB.le.trans hbB
    positivity
  -- one ballot at a time
  have key : ∀ i, c * v i + B / m * (1 - v i / z) ≤
      b / m * ∑ y, u i y + w (P i x) * z := by
    intro i
    obtain ⟨hv, _, hcap, htot⟩ := hcredit i
    have hj : 1 ≤ (P i x : ℕ) + 1 := Nat.succ_pos _
    have ha := hs.pos (l i) hj
    have he := hs.extra_nonneg (l i) hj
    set v := v i
    set s := ∑ y, u i y
    have hs₁ : 1 ≤ s := by
      have := mul_nonneg he hv
      linarith
    by_cases hJ : (P i x : ℕ) + 1 ≤ Nat.sqrt m
    · have h₂ : price m a t B (l i) ((P i x : ℕ) + 1) ≤ w (P i x) := by
        rw [hw, priceScores, if_pos hJ]; exact h.le_top hB hj (l i)
      rw [← hl i]
      refine (ballot_pays (M := m) hB hmr hzpos ha hv hcap (le_max_right 0 _) h₂ htot).trans ?_
      have : B / m * s ≤ b / m * s := by gcongr
      linarith
    · have h₂ : w (P i x) = 0 := by rw [hw, priceScores, if_neg hJ]
      have h₃ : √(m:ℝ) ≤ ((P i x : ℕ) + 1 : ℕ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
        have := Nat.lt_succ_sqrt' m
        have h₄ : m ≤ ((P i x : ℕ) + 1) ^ 2 :=
          this.le.trans (Nat.pow_le_pow_left (by omega) 2)
        exact_mod_cast h₄
      have h₄ : ((P i x : ℕ) + 1 : ℕ) * v ≤ s := by
        have : (((P i x : ℕ) + 1 : ℕ) : ℝ) * v ≤
          1 + ((((P i x : ℕ) + 1 : ℕ) : ℝ) - a (l i) (P i x + 1)) * v := by linarith
        exact this.trans htot
      have h₅ : u₀ * v ≤ √m * u₀ / m * s := by
        calc u₀ * v = √m * u₀ / m * (√m * v) := by
              have : √(m:ℝ) * √m = m := Real.mul_self_sqrt hmr.le
              field_simp
              linear_combination (-(u₀ * v)) * this
          _ ≤ √m * u₀ / m * (((P i x : ℕ) + 1 : ℕ) * v) := by gcongr
          _ ≤ _ := by gcongr
      have h₆ : c * v ≤ u₀ * v := mul_le_mul_of_nonneg_right (hl i ▸ hu₀ (l i)) hv
      have h₇ : B / m * (1 - v / z) ≤ B / m * s := by
        have : 0 ≤ v / z := div_nonneg hv hzpos.le
        have : 1 - v / z ≤ s := by linarith
        gcongr
      have h₈ : b / m * s = B / m * s + √m * u₀ / m * s := by rw [hb]; ring
      rw [h₂, zero_mul, add_zero, h₈]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have h₂ : ∑ i, v i = n * z := by rw [hz]; field_simp
  have h₃ : ∑ i, ∑ y, u i y = n * ∑ y, welfare u y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by unfold welfare; field_simp
  rw [h₂, h₃, mul_div_assoc, div_self hzpos.ne', mul_one, sub_self, mul_zero, add_zero] at hsum
  have h₄ : (n:ℝ) * (z * c) ≤
      n * (b / m * ∑ y, welfare u y + (∑ i, w (P i x)) / n * z) := by
    calc (n:ℝ) * (z * c) = c * (n * z) := by ring
      _ ≤ _ := hsum
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h₄ hnr

theorem Meets.mono {f : Rule m} (hf : f.Valid) {D : Domain m} {c c' : ℝ} (h : Meets f D c)
    (hc : c ≤ c') : Meets f D c' := fun n hn P u hu x =>
  (h n hn P u hu x).trans (mul_le_mul_of_nonneg_right hc (expected_nonneg hu (hf n P).1))

end

/-- **Upper bound.** Fixed rank scores attain the least total price to leading order. -/
theorem score_frontier_each {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (L : Type) (a : L → ℕ → ℝ)
    (t : L → ℝ), Attained m a t → Scales a → (∀ l, 0 < t l) → ∃ f : Rule m, ScoreRule f ∧
      PaysEach f a t ((1 + ε) * frontier m a t) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun m : ℕ => 4 / √(Real.log m)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hlog).const_div_atTop _
  filter_upwards [eventually_ge_atTop 2, h₃.eventually_le_const (by positivity : 0 < ε / 2)]
    with m hm h₃
  intro L a t h hs ht
  have : NeZero m := ⟨by omega⟩
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ∀ l, t l ≤ t l₀ := by
    obtain ⟨l₀, hl⟩ := h 1 one_pos 1 le_rfl
    refine ⟨l₀, fun l => ?_⟩
    have h₂ := hl l
    have h₃ : ∀ l, price m a t 1 l 1 = m / 4 * t l ^ 2 := fun l => by
      unfold price rest₀
      rw [hs.one, Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero, max_eq_right (ht l).le]
      ring
    rw [h₃, h₃] at h₂
    exact le_of_sq_le_sq (le_of_mul_le_mul_left h₂ (by positivity)) (ht l₀).le
  obtain ⟨hT, _, hu⟩ := target_le h hs hm l₀ (ht l₀)
  set T := frontier m a t with hTdef
  obtain ⟨B, hB, hBT⟩ := frontier_near (x := (1 + ε / 2) * T) (by rw [← hTdef]; nlinarith)
  have hrule : ScoreRule (scoreRule (priceScores m a t B) (B + √m * t l₀)) := by
    refine ⟨_, _, priceScores_nonneg h hs hB, priceScores_antitone h hs (by omega) hB, ?_, ?_, rfl⟩
    · have := ht l₀; positivity
    · have h₁ : 0 ≤ ∑ j, priceScores m a t B j :=
        Finset.sum_nonneg fun j _ => priceScores_nonneg h hs hB j
      have h₂ : 0 ≤ √m * t l₀ := mul_nonneg (Real.sqrt_nonneg _) (ht l₀).le
      linarith
  refine ⟨_, hrule, (score_pays h hs (by omega) hl₀ (ht l₀).le hB).mono hrule.valid ?_⟩
  have h₅ : 4 * T / √(Real.log m) ≤ ε / 2 * T := by
    calc 4 * T / √(Real.log m) = 4 / √(Real.log m) * T := by ring
      _ ≤ _ := by gcongr
  linarith

theorem score_frontier_pays {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (L : Type) (a : L → ℕ → ℝ)
    (t : L → ℝ), Attained m a t → Scales a → (∀ l, 0 < t l) → ∃ f : Rule m, ScoreRule f ∧
      ∀ l, Pays f (a l) ((1 + ε) * frontier m a t / t l) := by
  filter_upwards [score_frontier_each hε] with m hm L a t h hs ht
  obtain ⟨f, hf, hp⟩ := hm L a t h hs ht
  exact ⟨f, hf, fun l => hp.pays (ht l)⟩

theorem score_frontier {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (L : Type) (a : L → ℕ → ℝ)
    (t : L → ℝ) (D : L → Domain m), Attained m a t → Scales a → (∀ l, Ranked (D l) (a l)) →
    (∀ l, 0 < t l) → ∃ f : Rule m, ScoreRule f ∧
      ∀ l, Meets f (D l) ((1 + ε) * frontier m a t / t l) := by
  filter_upwards [score_frontier_pays hε] with m hm L a t D h hs hD ht
  obtain ⟨f, hf, hp⟩ := hm L a t h hs ht
  exact ⟨f, hf, fun l => (hp l).meets (hD l)⟩

end Voting

#print axioms Voting.score_frontier
