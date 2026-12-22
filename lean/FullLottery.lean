import FullModel
import FullMinimax
import FullList

/-! # A sufficient lottery on every profile (Lemma 4) -/

noncomputable section
namespace Voting
variable {m n : ℕ}

/-- The weights of candidates read along a ballot. -/
def along (p : Ballot m) (y : Fin m → ℝ) (j : ℕ) : ℝ :=
  if h : j < m then y (p.symm ⟨j, h⟩) else 0

theorem along_nonneg {p : Ballot m} {y : Fin m → ℝ} (hy : ∀ a, 0 ≤ y a) (j : ℕ) :
    0 ≤ along p y j := by
  unfold along; split
  · exact hy _
  · exact le_rfl

theorem along_apply (p : Ballot m) (y : Fin m → ℝ) (a : Fin m) : along p y (p a) = y a := by
  simp [along]

theorem sum_along (p : Ballot m) (y : Fin m → ℝ) (F : ℕ → ℝ) :
    ∑ a, y a * F (p a) = ∑ j ∈ Finset.range m, along p y j * F j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => along p y j * F j) m,
    ← Equiv.sum_comp p (fun j : Fin m => along p y j * F j)]
  exact Finset.sum_congr rfl fun a _ => by rw [along_apply]

theorem cum_along (p : Ballot m) (y : Fin m → ℝ) (a : Fin m) :
    ∑ b with p b ≤ p a, y b = cum (along p y) (p a) := by
  classical
  have h := sum_along p y (fun j => if j ≤ (p a : ℕ) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_filter, cum]
  have h₂ : ∑ b, (if p b ≤ p a then y b else 0) = ∑ b, if (p b : ℕ) ≤ (p a : ℕ) then y b else 0 :=
    Finset.sum_congr rfl fun b _ => by simp only [Fin.le_def]
  rw [h₂, h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  have := (p a).isLt
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The welfare obligation left on one ballot after spending the measure `y`. -/
theorem shortfall {p : Ballot m} {u : Util m} (hu : Consistent p u) {y : Fin m → ℝ}
    (hy : ∀ b, 0 ≤ y b) (d : ℝ) {g : ℝ} (a : Fin m) (hg : u a ≤ g) :
    d * u a - ∑ b, y b * u b ≤ g * max (d - ∑ b with p b ≤ p a, y b) 0 := by
  have h₁ : (∑ b with p b ≤ p a, y b) * u a ≤ ∑ b, y b * u b := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun b hb => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun b _ _ => mul_nonneg (hy b) (hu.1 b))
    exact mul_le_mul_of_nonneg_left (hu.2 b a (Finset.mem_filter.mp hb).2) (hy b)
  have h₂ : (d - ∑ b with p b ≤ p a, y b) * u a ≤ max (d - ∑ b with p b ≤ p a, y b) 0 * g :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu.1 a)).trans
      (mul_le_mul_of_nonneg_left hg (le_max_right _ _))
  linarith

/-- **The minimax step on a profile.** Ballot `i` prices a shortfall at position
`j` in scenario `l` by `k i l j`. If the list objective with these prices is at most
`V i`, some measure of mass `L` has mean priced shortfall at most `(∑ V i)/L`. -/
theorem measure_exists [NeZero m] {Λ : Type*} [Fintype Λ] [Nonempty Λ] (P : Profile n m)
    (k : Fin n → Λ → ℕ → ℝ) (hk : ∀ i l j, 0 ≤ k i l j) (d : Λ → ℝ)
    (φ : Fin n → ℕ → ℝ → ℝ) (hφ : ∀ i l j X, k i l j * max (d l - X) 0 ≤ φ i j X)
    (V : Fin n → ℝ) (hV : ∀ i, ListBound (φ i) m (V i)) {L : ℝ} (hL : 0 < L) :
    ∃ y : Fin m → ℝ, (∀ a, 0 ≤ y a) ∧ ∑ a, y a = L ∧
      ∀ a l, ∑ i, k i l (P i a) * max (d l - ∑ b with P i b ≤ P i a, y b) 0 ≤ (∑ i, V i) / L := by
  classical
  refine response (fun i a => Finset.univ.filter fun b => P i b ≤ P i a)
    (fun i l a => k i l (P i a)) (fun i l a => hk i l _) d hL V ?_
  intro q hq _ i
  let y : Fin m → ℝ := fun a => ∑ l, q a l
  have hy : ∀ a, 0 ≤ y a := fun a => Finset.sum_nonneg fun l _ => hq a l
  refine le_trans ?_ (hV i (along (P i) y) (along_nonneg hy))
  unfold score
  rw [← sum_along (P i) y (fun j => φ i j (cum (along (P i) y) j))]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← cum_along, Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hφ i l _ _) (hq a l)

/-- Expected welfare of a measure is additive in the measure. -/
theorem expected_add (q r : Fin m → ℝ) (u : Fin n → Util m) :
    expected (fun a => q a + r a) u = expected q u + expected r u := by
  simp only [expected, add_mul, Finset.sum_add_distrib]

theorem expected_smul (c : ℝ) (q : Fin m → ℝ) (u : Fin n → Util m) :
    expected (fun a => c * q a) u = c * expected q u := by
  simp only [expected, mul_assoc, Finset.mul_sum]

theorem expected_sum (q : Fin m → ℝ) (u : Fin n → Util m) :
    expected q u = (∑ i, ∑ b, q b * u i b) / n := by
  simp only [expected, welfare, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  exact Finset.sum_comm

/-- Rank caps of a domain, with positions counted from zero. -/
def Capped (D : Domain m) (g : ℕ → ℝ) : Prop :=
  ∀ (p : Ballot m) (u : Util m), u ∈ D → Consistent p u → ∀ a, u a ≤ g (p a)

/-- **Lemma 4 (a sufficient lottery).** A bound `F` on the list objective and a
baseline lottery of welfare at least `p₀` give one measure that meets every target
in every domain, at total mass `L + F/(L p₀)`. -/
theorem sufficient [NeZero m] (hn : 0 < n) {Λ : Type*} [Fintype Λ] [Nonempty Λ]
    (P : Profile n m) {D : Λ → Domain m} {g : Λ → ℕ → ℝ} (hg : ∀ l j, 0 ≤ g l j)
    (hcap : ∀ l, Capped (D l) (g l)) (d : Λ → ℝ)
    {v : Fin m → ℝ} (hv : Lottery v) {p₀ : ℝ} (hp : 0 < p₀)
    (hbase : ∀ l (u : Fin n → Util m), Admissible (D l) P u → p₀ ≤ expected v u)
    {φ : ℕ → ℝ → ℝ} (hφ : ∀ l j X, capReward (g l) (d l) j X ≤ φ j X)
    {F : ℝ} (hF₀ : 0 ≤ F) (hF : ListBound φ m F) {L : ℝ} (hL : 0 < L) :
    ∃ μ : Fin m → ℝ, (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = L + F / (L * p₀) ∧
      ∀ l (u : Fin n → Util m), Admissible (D l) P u → ∀ a, d l * welfare u a ≤ expected μ u := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨y, hy, hs, h⟩ := measure_exists P (fun _ l j => g l j) (fun _ l j => hg l j) d
    (fun _ => φ) (fun _ l j X => hφ l j X) (fun _ => F) (fun _ => hF) hL
  have hc : 0 ≤ F / (L * p₀) := div_nonneg hF₀ (mul_pos hL hp).le
  refine ⟨fun a => y a + F / (L * p₀) * v a, fun a => add_nonneg (hy a) (mul_nonneg hc (hv.1 a)),
    by rw [Finset.sum_add_distrib, hs, ← Finset.mul_sum, hv.2, mul_one], ?_⟩
  intro l u hu a
  rw [expected_add, expected_smul]
  have h₁ : F / L ≤ F / (L * p₀) * expected v u := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hbase l u hu) hc)
    field_simp
  have h₂ : d l * welfare u a - expected y u ≤ F / L := by
    have hsum : ∑ i, (d l * u i a - ∑ b, y b * u i b) ≤ n * F / L := by
      refine le_trans (Finset.sum_le_sum fun i _ =>
        shortfall (hu i).2 hy (d l) a (hcap l (P i) (u i) (hu i).1 (hu i).2 a)) ?_
      simpa using h a l
    rw [expected_sum, welfare, ← mul_div_assoc, ← sub_div, div_le_iff₀ hn', Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact hsum.trans (le_of_eq (by ring))
  linarith

/-- Dividing a measure by its mass turns targets into guarantees. -/
theorem normalize {D : Domain m} {P : Profile n m} {μ : Fin m → ℝ} (hμ : ∀ a, 0 ≤ μ a) {M : ℝ}
    (hM : 0 < M) (hs : ∑ a, μ a = M) :
    Lottery (fun a => M⁻¹ * μ a) ∧ ∀ d : ℝ, 0 < d → ∀ u : Fin n → Util m, Admissible D P u →
      ∀ a, d * welfare u a ≤ expected μ u →
        welfare u a ≤ M / d * expected (fun a => M⁻¹ * μ a) u := by
  refine ⟨⟨fun a => mul_nonneg (inv_nonneg.mpr hM.le) (hμ a), by
    rw [← Finset.mul_sum, hs, inv_mul_cancel₀ hM.ne']⟩, ?_⟩
  intro d hd u _ a h
  rw [expected_smul]
  have : M / d * (M⁻¹ * expected μ u) = expected μ u / d := by field_simp
  rw [this, le_div_iff₀ hd]
  linarith

/-- The uniform lottery. -/
def uniform (m : ℕ) : Fin m → ℝ := fun _ => (m:ℝ)⁻¹

theorem uniform_lottery [NeZero m] : Lottery (uniform m) := by
  have h : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg m), ?_⟩
  simp [uniform, h]

/-- On balanced utilities the uniform lottery has welfare at least `1/m`. -/
theorem uniform_welfare (hn : 0 < n) {D : Domain m} {P : Profile n m} {u : Fin n → Util m}
    (hu : Admissible D P u) (hD : ∀ i, 1 ≤ ∑ a, u i a) : (m:ℝ)⁻¹ ≤ expected (uniform m) u := by
  have _ := hu
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [expected_sum, le_div_iff₀ hn']
  have h : ∀ i, (m:ℝ)⁻¹ ≤ ∑ b, uniform m b * u i b := fun i => by
    simp only [uniform, ← Finset.mul_sum]
    exact le_mul_of_one_le_right (inv_nonneg.mpr (Nat.cast_nonneg m)) (hD i)
  calc (m:ℝ)⁻¹ * n = ∑ _i : Fin n, (m:ℝ)⁻¹ := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

/-- The least mass in Lemma 4 is `2 √(F/p₀)`. -/
theorem best_mass {F p₀ : ℝ} (hF : 0 < F) (hp : 0 < p₀) :
    0 < Real.sqrt (F / p₀) ∧
      Real.sqrt (F / p₀) + F / (Real.sqrt (F / p₀) * p₀) = 2 * Real.sqrt (F / p₀) := by
  have h : 0 < F / p₀ := div_pos hF hp
  have hs := Real.sqrt_pos.mpr h
  refine ⟨hs, ?_⟩
  have h₂ := Real.mul_self_sqrt h.le
  have h₃ : F = Real.sqrt (F / p₀) * Real.sqrt (F / p₀) * p₀ := by
    rw [h₂]; field_simp
  have h₄ : F / (Real.sqrt (F / p₀) * p₀) = Real.sqrt (F / p₀) := by
    rw [div_eq_iff (mul_pos hs hp).ne']
    linarith
  rw [h₄]; ring

end Voting
#print axioms Voting.sufficient
#print axioms Voting.best_mass
