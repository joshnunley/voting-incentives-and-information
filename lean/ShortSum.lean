import ShortRange
import SPTable

/-! # Unit sum with short ballots: finite bounds -/

noncomputable section
open scoped ENNReal
namespace Voting
variable {m : ℕ}

theorem harmonic_real (r : ℕ) : ((harmonic r : ℚ) : ℝ) = ∑ j ∈ Finset.range r, 1 / ((j:ℝ) + 1) := by
  simp [harmonic]

theorem unitSum_value {p : Ballot m} {u : Util m} (hu : u ∈ unitSum m) (hc : Consistent p u)
    (x : Fin m) : u x * ((p x : ℕ) + 1) ≤ 1 := by
  have : NeZero m := ⟨by have := x.pos; omega⟩
  have h₁ := ((powNorm 1 m).domain_ranked false).cap p u ((powNorm_one_domain hc.1).mpr hu) hc x
  rw [powNorm_prefix 1 (Nat.succ_pos _) (p x).isLt] at h₁
  simpa [powExp] using h₁

/-- Harmonic scores through position `r`. -/
def harmScore (m r : ℕ) (g : ℝ) (j : Fin m) : ℝ := if (j:ℕ) < r then g / ((j:ℕ) + 1) else 0

theorem harmScore_nonneg (r : ℕ) {g : ℝ} (hg : 0 ≤ g) (j : Fin m) : 0 ≤ harmScore m r g j := by
  unfold harmScore; split_ifs <;> positivity

theorem harmScore_antitone (r : ℕ) {g : ℝ} (hg : 0 ≤ g) : Antitone (harmScore m r g) := by
  intro i j hij
  have h : (i:ℕ) ≤ j := hij
  have h' : ((i:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast h
  unfold harmScore
  split_ifs with h₁ h₂ h₂
  · gcongr
  · omega
  · positivity
  · exact le_rfl

theorem harmScore_sum {r : ℕ} (hr : r ≤ m) (g : ℝ) :
    ∑ j, harmScore m r g j = g * (harmonic r : ℚ) := by
  unfold harmScore
  rw [Fin.sum_univ_eq_sum_range fun j => if j < r then g / ((j:ℝ) + 1) else 0,
    ← Finset.sum_filter, harmonic_real, Finset.mul_sum]
  have h₁ : (Finset.range m).filter (fun j => j < r) = Finset.range r := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h₁]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Upper bound for unit sum.** The bound `m y` is the positive root of
`m y ^ 2 = m y / (r + 1) + H_r`, for every `r` up to the length `t`. -/
theorem sum_upper (hm : 0 < m) {t r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t ≤ m) {y : ℝ}
    (hy : 0 < y) (h : m * y ^ 2 = m * (y / (r + 1)) + (harmonic r : ℚ)) :
    ∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ Short t f ∧ Meets f (unitSum m) (m * y) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hH : (0:ℝ) < (harmonic r : ℚ) := by exact_mod_cast harmonic_pos (by omega)
  set δ := 1 / ((r:ℝ) + 1) with hδ
  have hδ₀ : 0 < δ := by positivity
  have h' : m * y ^ 2 = m * (y * δ) + (harmonic r : ℚ) := by rw [h, hδ]; ring
  have hδy : δ < y := by
    by_contra hcon
    have : m * (y * y) ≤ m * (y * δ) := by have := not_lt.mp hcon; gcongr
    nlinarith
  have hg : 0 ≤ 1 / y ^ 2 := by positivity
  have hw := harmScore_nonneg (m := m) r hg
  have hM : 0 < m + ∑ j, harmScore m r (1 / y ^ 2) j := by
    have : 0 ≤ ∑ j, harmScore m r (1 / y ^ 2) j := Finset.sum_nonneg fun j _ => hw j
    linarith
  have hs : ScoreRule (scoreRule (harmScore m r (1 / y ^ 2)) m) :=
    ⟨_, _, hw, harmScore_antitone r hg, hmr.le, hM, rfl⟩
  refine ⟨_, hs.valid, hs, (scoreRule_short (t := r) (fun j hj => if_neg (not_lt.mpr hj)) _).mono hrt, ?_⟩
  have h₁ := score_meets hm hw (D := unitSum m) (θ := (2 * y - δ) / y ^ 2)
    (div_pos (by linarith) (by positivity)) (fun p u hu hc x => by
      have h₂ := unitSum_value hu hc x
      have h₃ : 0 ≤ u x * (p x : ℕ) := mul_nonneg (hc.1 x) (Nat.cast_nonneg _)
      linarith) fun z hz _ => ⟨z / y ^ 2, 1 - z / y ^ 2 * δ, by
        have : z / y ^ 2 * z + (1 - z / y ^ 2 * δ) - (2 * y - δ) / y ^ 2 * z = (z / y - 1) ^ 2 := by
          field_simp; ring
        linarith [sq_nonneg (z / y - 1)], fun p u hu hc x => by
      have h₂ := unitSum_value hu hc x
      have h₃ : ∑ y, u y = 1 := hu
      have h₄ : 0 ≤ z / y ^ 2 := by positivity
      have hj : (0:ℝ) < (p x : ℕ) + 1 := by positivity
      rw [h₃]
      unfold harmScore
      split_ifs with hlt
      · have h₅ : u x ≤ 1 / ((p x : ℕ) + 1) := by rwa [le_div_iff₀ hj]
        have h₆ : 1 / y ^ 2 / ((p x : ℕ) + 1) * z = z / y ^ 2 * (1 / ((p x : ℕ) + 1)) := by ring
        rw [h₆]
        nlinarith [mul_le_mul_of_nonneg_left h₅ h₄, mul_nonneg h₄ hδ₀.le]
      · have h₅ : u x ≤ δ := by
          rw [hδ, le_div_iff₀ (by positivity)]
          have : (r:ℝ) ≤ (p x : ℕ) := by exact_mod_cast not_lt.mp hlt
          nlinarith [hc.1 x]
        nlinarith [mul_le_mul_of_nonneg_left h₅ h₄]⟩
  have h₂ : (m + ∑ j, harmScore m r (1 / y ^ 2) j) / ((2 * y - δ) / y ^ 2) = m * y := by
    have h₃ : 0 < 2 * y - δ := by linarith
    rw [harmScore_sum (hrt.trans htm)]
    rw [div_div_eq_mul_div, div_eq_iff h₃.ne']
    field_simp
    linear_combination (-1 : ℝ) * h'
  rwa [h₂] at h₁

/-- Kinds for unit sum: the tested name `t`, auxiliary names among the first `k` and the last `W`,
main names. -/
def sumKind (m t k W : ℕ) (x : Fin m) : Fin 3 :=
  if (x:ℕ) = t then 0 else if (x:ℕ) < k ∨ m ≤ (x:ℕ) + W then 1 else 2

theorem flat_unitSum {l : ℕ} (hl : 1 ≤ l) : Flat (unitSum m) l (1 / l) := by
  classical
  intro S hS
  have hlr : (0:ℝ) < l := Nat.cast_pos.mpr hl
  change ∑ a, (if a ∈ S then 1 / (l:ℝ) else 0) = 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS, nsmul_eq_mul,
    mul_one_div_cancel hlr.ne']

/-- **Test for unit sum.** A share `α` of the voters put the tested name at position `r` and
split one unit through it. The others split one unit through position `t`, where it stands. -/
theorem sum_test {s : Fin m → ℝ} {d : ℝ} {t k W L N q r : ℕ} (hk : k ≤ t) (hW : 1 ≤ W)
    (hgap : t + k + W + 1 ≤ m) (hr : r < k)
    (h : Fair s (N * L * Fintype.card (Keep (sumKind m t k W))) (unitSum m) d) (hs : Lottery s)
    (hst : ∀ j : Fin m, t ≤ j → s j = s ⟨t, by omega⟩) (hd : 0 ≤ d) (hN : 0 < N) (hL : 0 < L)
    (hqN : q ≤ N) {M B α z : ℝ} (hM₀ : 0 < M) (hM : M ≤ m - k - W - 1)
    (hB : B = ∑ x with sumKind m t k W x = 2, s x) (hα : α = q / N)
    (hz : z = α / (r + 1) + (1 - α) / (t + 1)) :
    z ≤ d * ((α * s ⟨r, by omega⟩ + 1 / (m - t)) * z + k / (t + 1) / W + (α + B) / M) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hWr : (0:ℝ) < W := Nat.cast_pos.mpr hW
  let a : Fin m := ⟨t, by omega⟩
  have ha : ∀ x, sumKind m t k W x = 0 ↔ x = a := by
    intro x
    unfold sumKind
    split_ifs with h₁ h₂
    · simp [a, Fin.ext_iff, h₁]
    · simp [a, Fin.ext_iff, h₁]
    · simp [a, Fin.ext_iff, h₁]
  let p₁ : Ballot m := Equiv.subLeft (⟨t + r, by omega⟩ : Fin m)
  have hp₁ : ∀ x, (p₁ x : ℕ) = if (x:ℕ) ≤ t + r then t + r - x else m + (t + r) - x :=
    fun x => reflect_val _ x
  have hp₁a : p₁ a = ⟨r, by omega⟩ := Fin.ext (by
    rw [hp₁]; simp only [a]; rw [if_pos (by omega)]; omega)
  have hr₁ : (0:ℝ) ≤ 1 / (r + 1 : ℕ) := by positivity
  have ht₁ : (0:ℝ) ≤ 1 / (t + 1 : ℕ) := by positivity
  have hone : ∀ x, sumKind m t k W x = 1 → (x:ℕ) ≠ t ∧ ((x:ℕ) < k ∨ m ≤ (x:ℕ) + W) := by
    intro x hx
    unfold sumKind at hx
    split_ifs at hx with h₃ h₄
    · exact absurd hx (by decide)
    · exact ⟨h₃, h₄⟩
    · exact absurd hx (by decide)
  have hu₁ : prefixUtil p₁ (r + 1) (1 / (r + 1 : ℕ)) a = 1 / (r + 1) := by
    rw [prefixUtil_apply, hp₁a, if_pos (Nat.lt_succ_self r)]; push_cast; rfl
  have hu₂ : prefixUtil (1 : Ballot m) (t + 1) (1 / (t + 1 : ℕ)) a = 1 / (t + 1) := by
    rw [prefixUtil_apply]
    refine (if_pos (Nat.lt_succ_self t)).trans ?_
    push_cast; rfl
  have h₁ := h.two hs hd (fun σ u hu => (Equiv.sum_comp σ u).trans hu) hN hL hqN ha
    (p₁ := p₁) (p₂ := 1)
    (u₁ := prefixUtil p₁ (r + 1) (1 / (r + 1 : ℕ))) (u₂ := prefixUtil 1 (t + 1) (1 / (t + 1 : ℕ)))
    ⟨prefixUtil_mem (by omega) (flat_unitSum (by omega)) _, prefixUtil_consistent _ _ hr₁⟩
    ⟨prefixUtil_mem (by omega) (flat_unitSum (by omega)) _, prefixUtil_consistent _ _ ht₁⟩
    (M := M) (W := W) (f₁ := 0) (f₂ := k / (t + 1)) (e₁ := 1) (e₂ := 1) (B := B) (α := α) (z := z)
    hM₀ hWr
    (by
      refine hM.trans ?_
      have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun x : Fin m => sumKind m t k W x = 2
      rw [Finset.card_univ, Fintype.card_fin] at h₂
      have h₃ : (Finset.univ.filter fun x : Fin m => ¬ sumKind m t k W x = 2).card ≤ k + W + 1 := by
        have h₄ : (Finset.univ.filter fun x : Fin m => ¬ sumKind m t k W x = 2) ⊆
            ((Finset.univ.filter fun x : Fin m => 0 ≤ (x:ℕ) ∧ (x:ℕ) < k) ∪
              (Finset.univ.filter fun x : Fin m => m - W ≤ (x:ℕ) ∧ (x:ℕ) < m)) ∪
              (Finset.univ.filter fun x : Fin m => t ≤ (x:ℕ) ∧ (x:ℕ) < t + 1) := by
          intro x hx
          have h₅ := (Finset.mem_filter.mp hx).2
          have h₆ := x.isLt
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold sumKind at h₅
          split_ifs at h₅ with h₇ h₈
          · omega
          · omega
          · exact absurd rfl h₅
        refine (Finset.card_le_card h₄).trans ((Finset.card_union_le _ _).trans
          (add_le_add ((Finset.card_union_le _ _).trans (add_le_add (card_between m 0 k)
            ((card_between m (m - W) m).trans (by omega)))) ((card_between m t (t + 1)).trans (by omega))))
      have h₄ : (m:ℝ) ≤ (Finset.univ.filter fun x : Fin m => sumKind m t k W x = 2).card +
          (k + W + 1) := by
        exact_mod_cast (by omega :
          m ≤ (Finset.univ.filter fun x : Fin m => sumKind m t k W x = 2).card + (k + W + 1))
      linarith)
    (by
      have h₂ : ((Finset.univ : Finset (Fin W)).card) ≤
          (Finset.univ.filter fun x : Fin m => sumKind m t k W x = 1).card := by
        refine Finset.card_le_card_of_injOn (fun i => ⟨m - W + i, by have := i.isLt; omega⟩)
          (fun i _ => ?_) fun i _ j _ hij => ?_
        · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          exact (if_neg (by simp only; omega)).trans (if_pos (Or.inr (by simp only; omega)))
        · have := congrArg Fin.val hij
          simp only at this
          exact Fin.ext (by omega)
      rw [Finset.card_univ, Fintype.card_fin] at h₂
      exact_mod_cast h₂)
    (le_of_eq (Finset.sum_eq_zero fun x hx => by
      obtain ⟨h₂, h₃⟩ := hone x (Finset.mem_filter.mp hx).2
      have h₄ := x.isLt
      rw [prefixUtil_apply]
      refine if_neg ?_
      rw [hp₁]
      split_ifs <;> omega))
    (by
      have h₂ : ∑ x with sumKind m t k W x = 1, prefixUtil (1 : Ballot m) (t + 1) (1 / (t + 1 : ℕ)) x ≤
          ∑ _x ∈ Finset.univ.filter fun x : Fin m => (x:ℕ) < k, 1 / ((t + 1 : ℕ) : ℝ) := by
        have h₅ : ∀ x : Fin m, prefixUtil (1 : Ballot m) (t + 1) (1 / (t + 1 : ℕ)) x =
            if (x:ℕ) < t + 1 then 1 / ((t + 1 : ℕ) : ℝ) else 0 := fun x => rfl
        simp only [h₅]
        rw [← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => ht₁
        obtain ⟨h₃, h₄⟩ := (Finset.mem_filter.mp hx).2
        have h₅ := hone x h₃
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      refine h₂.trans (le_of_eq ?_)
      rw [Finset.sum_const, Fin.card_filter_val_lt, min_eq_right (by omega), nsmul_eq_mul]
      push_cast; ring)
    ((prefixUtil_sum_le p₁ (by omega) hr₁ _).trans (le_of_eq (mul_one_div_cancel (by positivity))))
    ((prefixUtil_sum_le 1 (by omega) ht₁ _).trans (le_of_eq (mul_one_div_cancel (by positivity))))
    (by rw [hB]; exact le_rfl) hα (by rw [hu₁, hu₂, hz]; ring)
  rw [hp₁a] at h₁
  have hlow : s ((1 : Ballot m) a) ≤ 1 / (m - t) := unseen_le hs (by omega) hst
  have hB₀ : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun x _ => hs.1 x
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  have hα₁ : α ≤ 1 := by rw [hα, div_le_one hNr]; exact_mod_cast hqN
  have hz₀ : 0 ≤ z := by
    have : 0 ≤ 1 - α := by linarith
    rw [hz]; positivity
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hd)
  have h₂ : (1 - α) * s ((1 : Ballot m) a) ≤ 1 / (m - t) :=
    (mul_le_of_le_one_left (hs.1 _) (by linarith)).trans hlow
  have h₃ : (1 - α) * B ≤ B := mul_le_of_le_one_left hB₀ (by linarith)
  have h₄ : α * 1 + (1 - α) * 1 = 1 := by ring
  have h₅ : α * 0 + (1 - α) * (k / (t + 1)) ≤ k / ((t:ℝ) + 1) := by
    rw [mul_zero, zero_add]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  rw [h₄, mul_one_div]
  gcongr

end Voting

#print axioms Voting.sum_upper
#print axioms Voting.sum_test
