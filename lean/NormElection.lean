import FullGroups

/-! # Elections with several types of ballots

Each type of ballot shows one member of each of its own groups at prescribed ranks. Fillers in a
random order take the other ranks, and the members that are not shown come last. A comparison tests
one member. The ballots that show it approve the prefix that ends there. Every other ballot
approves a prefix whose length depends on the comparison and on the type of the ballot. -/

noncomputable section
namespace Voting
variable {m : ℕ}

section
variable {S : Type*} [Fintype S] [DecidableEq S] {r : S → ℕ} (pos : ∀ s, Fin (r s) → ℕ)
  (k : (s : S) × Fin (r s) → ℕ) (F : ℕ) (n : S → ℕ)

/-- A type of ballot together with one of its groups. -/
abbrev Slot (r : S → ℕ) := (s : S) × Fin (r s)
abbrev Team := (c : Slot r) × Fin (k c)
abbrev Person := Team k ⊕ Fin F
/-- A voter has a type, a choice from every group, and an order of the fillers. -/
abbrev Voter := ((s : S) × Fin (n s)) × ((c : Slot r) → Fin (k c)) × Equiv.Perm (Fin F)

/-- The `z`-th rank that shows no member. -/
def vacant (s : S) (z : ℕ) : ℕ := Nat.nth (fun q => ∀ i, pos s i ≠ q) z

/-- A number beyond all ranks in use. -/
def beyond : ℕ := 1 + ∑ s, (∑ i, pos s i + vacant pos s F)

/-- Listing order of a voter. -/
def pollKey (v : Voter k F n) : Person k F → ℕ
  | .inl a => if a.1.1 = v.1.1 ∧ v.2.1 a.1 = a.2 then pos a.1.1 a.1.2
      else beyond pos F + Fintype.equivFin (Team k) a
  | .inr z => vacant pos v.1.1 (v.2.2 z)

variable {pos k F n}

omit [Fintype S] [DecidableEq S] in
theorem free_infinite (s : S) : (Set.ofPred fun q => ∀ i, pos s i ≠ q).Infinite := by
  have h : (Set.range (pos s)).Finite := Set.finite_range _
  refine h.infinite_compl.mono fun q hq => ?_
  exact fun i hi => hq ⟨i, hi⟩

omit [Fintype S] [DecidableEq S] in
theorem vacant_mono (s : S) : StrictMono (vacant pos s) := Nat.nth_strictMono (free_infinite s)

omit [Fintype S] [DecidableEq S] in
theorem vacant_free (s : S) (z : ℕ) (i : Fin (r s)) : pos s i ≠ vacant pos s z :=
  Nat.nth_mem_of_infinite (free_infinite s) z i

omit [DecidableEq S] in
theorem pos_lt_beyond (s : S) (i : Fin (r s)) : pos s i < beyond pos F := by
  have h₁ : pos s i ≤ ∑ i, pos s i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₂ : ∑ i, pos s i + vacant pos s F ≤ ∑ s, (∑ i, pos s i + vacant pos s F) :=
    Finset.single_le_sum (f := fun s => ∑ i, pos s i + vacant pos s F) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
  unfold beyond; omega

omit [DecidableEq S] in
theorem vacant_lt_beyond (s : S) : vacant pos s F < beyond pos F := by
  have h₂ : ∑ i, pos s i + vacant pos s F ≤ ∑ s, (∑ i, pos s i + vacant pos s F) :=
    Finset.single_le_sum (f := fun s => ∑ i, pos s i + vacant pos s F) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
  unfold beyond; omega

omit [DecidableEq S] in
theorem le_beyond (s : S) : F ≤ beyond pos F :=
  ((vacant_mono s).le_apply).trans (vacant_lt_beyond s).le

theorem pollKey_injective (hpos : ∀ s, StrictMono (pos s)) (v : Voter k F n) :
    Function.Injective (pollKey pos k F n v) := by
  rintro (⟨⟨s, i⟩, x⟩ | y) (⟨⟨s', i'⟩, x'⟩ | z) h
  · simp only [pollKey] at h
    split_ifs at h with h₁ h₂ h₂
    · obtain ⟨rfl, h₁⟩ := h₁
      obtain ⟨h₃, h₂⟩ := h₂
      subst h₃
      have := (hpos _).injective h
      subst this
      rw [← h₁, ← h₂]
    · have := pos_lt_beyond (pos := pos) (F := F) s i; omega
    · have := pos_lt_beyond (pos := pos) (F := F) s' i'; omega
    · exact congrArg _ ((Fintype.equivFin (Team k)).injective (Fin.ext (by omega)))
  · simp only [pollKey] at h
    split_ifs at h with h₁
    · obtain ⟨rfl, h₁⟩ := h₁
      exact absurd h (vacant_free _ _ _)
    · have h₂ := vacant_mono (pos := pos) v.1.1 (v.2.2 z).isLt
      have h₃ := vacant_lt_beyond (pos := pos) (F := F) v.1.1
      omega
  · simp only [pollKey] at h
    split_ifs at h with h₁
    · obtain ⟨rfl, h₁⟩ := h₁
      exact absurd h.symm (vacant_free _ _ _)
    · have h₂ := vacant_mono (pos := pos) v.1.1 (v.2.2 y).isLt
      have h₃ := vacant_lt_beyond (pos := pos) (F := F) v.1.1
      omega
  · simp only [pollKey] at h
    exact congrArg _ (v.2.2.injective (Fin.ext ((vacant_mono _).injective h)))

/-- Every prefix of at most `F` ranks is filled. -/
theorem card_poll (hpos : ∀ s, StrictMono (pos s)) (v : Voter k F n) {q : ℕ} (hq : q ≤ F) :
    (Finset.univ.filter fun a => pollKey pos k F n v a < q).card = q := by
  classical
  have h : (Finset.univ.filter fun a => pollKey pos k F n v a < q).image (pollKey pos k F n v) =
      Finset.range q := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, h₁, rfl⟩; exact h₁
    · intro hp
      by_cases hi : ∃ i, pos v.1.1 i = p
      · obtain ⟨i, hi⟩ := hi
        have : pollKey pos k F n v (.inl ⟨⟨v.1.1, i⟩, v.2.1 ⟨v.1.1, i⟩⟩) = p := by
          simp [pollKey, hi]
        exact ⟨_, this.trans_lt hp, this⟩
      · push Not at hi
        have h₁ : Nat.count (fun q => ∀ i, pos v.1.1 i ≠ q) p ≤ p := Nat.count_le _
        have h₂ : vacant pos v.1.1 (Nat.count (fun q => ∀ i, pos v.1.1 i ≠ q) p) = p :=
          Nat.nth_count hi
        have : pollKey pos k F n v
            (.inr (v.2.2.symm ⟨Nat.count (fun q => ∀ i, pos v.1.1 i ≠ q) p, by omega⟩)) = p := by
          simp [pollKey, h₂]
        exact ⟨_, this.trans_lt hp, this⟩
  rw [← Finset.card_image_of_injective _ (pollKey_injective hpos v), h, Finset.card_range]

/-- The size of the electorate. -/
theorem card_voter : (Fintype.card (Voter k F n) : ℝ) =
    (∑ s, (n s : ℝ)) * (Fintype.card ((c : Slot r) → Fin (k c)) * Fintype.card (Equiv.Perm (Fin F))) := by
  simp [Fintype.card_prod, Fintype.card_sigma]

theorem sum_type (G : S → ℝ) : ∑ v : Voter k F n, G v.1.1 =
    (∑ s, n s * G s) *
      (Fintype.card ((c : Slot r) → Fin (k c)) * Fintype.card (Equiv.Perm (Fin F))) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.mul_sum, Fintype.sum_sigma, mul_comm]
  simp

/-- Every member of a group is chosen equally often within each type. -/
theorem sum_chosen (hk : ∀ c, 0 < k c) (c : Slot r) (x : Fin (k c)) (G : S → ℝ) :
    ∑ v : Voter k F n, (if v.2.1 c = x then G v.1.1 else 0) =
      (∑ v : Voter k F n, G v.1.1) / k c := by
  have hk' : (k c : ℝ) ≠ 0 := by exact_mod_cast (hk c).ne'
  rw [eq_div_iff hk']
  have h : ∀ y : Fin (k c), ∑ v : Voter k F n, (if v.2.1 c = y then G v.1.1 else 0) =
      ∑ v : Voter k F n, (if v.2.1 c = x then G v.1.1 else 0) := by
    intro y
    let σ : ((c : Slot r) → Fin (k c)) ≃ ((c : Slot r) → Fin (k c)) :=
      Equiv.piCongrRight fun c' => if h : c' = c then
        Equiv.swap (h ▸ x) (h ▸ y) else Equiv.refl _
    have hσ : ∀ t : (c : Slot r) → Fin (k c), σ t c = Equiv.swap x y (t c) := fun t => by simp [σ]
    refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (σ.prodCongr (Equiv.refl _))) _ _ fun v => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, hσ]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro rfl; exact Equiv.swap_apply_right _ _
    · intro h
      have := (Equiv.swap x y).injective (h.trans (Equiv.swap_apply_right x y).symm)
      exact this
  have h₂ : ∑ y : Fin (k c), ∑ v : Voter k F n, (if v.2.1 c = y then G v.1.1 else 0) =
      ∑ v : Voter k F n, G v.1.1 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by simp
  rw [← h₂, Finset.sum_congr rfl fun y _ => h y]
  simp [mul_comm]

end

/-! ### Utilities of one comparison -/

section
variable {S : Type*} [Fintype S] [DecidableEq S] {r : S → ℕ} {pos : ∀ s, Fin (r s) → ℕ}
  {k : (s : S) × Fin (r s) → ℕ} {F : ℕ} {n : S → ℕ}
  (e : Slot r → ℝ) (len : Slot r → S → ℕ) (h : Slot r → S → ℝ)

/-- The voter shows the tested member. -/
def Shows (c : Slot r) (x : Fin (k c)) (v : Voter k F n) : Prop := c.1 = v.1.1 ∧ v.2.1 c = x

instance (c : Slot r) (x : Fin (k c)) (v : Voter k F n) : Decidable (Shows c x v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Utility in the comparison for member `x` of group `c`. -/
def pollUtil (pos : ∀ s, Fin (r s) → ℕ) (c : Slot r) (x : Fin (k c)) (v : Voter k F n)
    (a : Person k F) : ℝ :=
  if Shows c x v then (if pollKey pos k F n v a < pos c.1 c.2 + 1 then e c else 0)
  else if pollKey pos k F n v a < len c v.1.1 then h c v.1.1 else 0

variable {e len h}

omit [Fintype S] [DecidableEq S] in
theorem sum_below {A : Type*} [Fintype A] (κ : A → ℕ) (q : ℕ) (y : ℝ) :
    ∑ a, (if κ a < q then y else 0) = (Finset.univ.filter fun a => κ a < q).card * y := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem pollUtil_nonneg (he : ∀ c, 0 ≤ e c) (hh : ∀ c s, 0 ≤ h c s) (c : Slot r) (x : Fin (k c))
    (v : Voter k F n) (a : Person k F) : 0 ≤ pollUtil e len h pos c x v a := by
  unfold pollUtil
  split_ifs
  exacts [he c, le_rfl, hh c _, le_rfl]

/-- The welfare of the tested member. -/
theorem sum_rival (hk : ∀ c, 0 < k c) (hF : 0 < Fintype.card (Voter k F n)) {π : S → ℝ}
    (hπ : ∀ s, π s * ∑ s, (n s : ℝ) = n s) (hlen : ∀ c s, len c s ≤ F) (c : Slot r) (x : Fin (k c)) :
    ∑ v, pollUtil (F := F) (n := n) e len h pos c x v (.inl ⟨c, x⟩) =
      Fintype.card (Voter k F n) * (π c.1 * e c / k c) := by
  have _ := hF
  have h₁ : ∀ v : Voter k F n, pollUtil e len h pos c x v (.inl ⟨c, x⟩) =
      if v.2.1 c = x then (if c.1 = v.1.1 then e c else 0) else 0 := by
    intro v
    by_cases hv : Shows c x v
    · have hv' := hv
      obtain ⟨h₁, h₂⟩ := hv'
      simp [pollUtil, hv, pollKey, ← h₁, h₂]
    · rw [pollUtil, if_neg hv]
      have h₂ : pollKey pos k F n v (.inl ⟨c, x⟩) =
          beyond pos F + Fintype.equivFin (Team k) ⟨c, x⟩ := if_neg hv
      have h₃ := (hlen c v.1.1).trans (le_beyond (pos := pos) v.1.1)
      rw [h₂, if_neg (by omega)]
      split_ifs with h₄ h₅
      · exact absurd ⟨h₅, h₄⟩ hv
      · rfl
      · rfl
  simp only [h₁]
  rw [sum_chosen hk c x fun s => if c.1 = s then e c else 0,
    sum_type fun s => if c.1 = s then e c else 0, card_voter]
  have h₂ : ∑ s, (n s : ℝ) * (if c.1 = s then e c else 0) = n c.1 * e c := by simp
  rw [h₂, ← hπ c.1]
  ring

/-- What one member collects over all comparisons, on the ballots that show it. -/
theorem sum_member (hk : ∀ c, 0 < k c) {π : S → ℝ} (hπ : ∀ s, π s * ∑ s, (n s : ℝ) = n s)
    (hlen : ∀ c s, len c s ≤ F) (he : ∀ c, 0 ≤ e c) (hh : ∀ c s, 0 ≤ h c s)
    (hpos : ∀ s, StrictMono (pos s)) {ω : Slot r → ℝ} (hω : ∀ c, 0 ≤ ω c) {B : ℝ}
    (hB : ∀ c₀ : Slot r, π c₀.1 * (∑ j with c₀.2 ≤ j, ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩ +
      ∑ c, k c * (ω c * if pos c₀.1 c₀.2 < len c c₀.1 then h c c₀.1 else 0)) ≤ B * k c₀)
    (a : Team k) : ∑ c : Team k, ω c.1 *
      ∑ v : Voter k F n, pollUtil e len h pos c.1 c.2 v (.inl a) ≤
        Fintype.card (Voter k F n) * B := by
  obtain ⟨c₀, x₀⟩ := a
  have hkp : (0:ℝ) < k c₀ := by exact_mod_cast hk c₀
  set Z : S → ℝ := fun s => if c₀.1 = s then
    (∑ j with c₀.2 ≤ j, ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩ +
      ∑ c, k c * (ω c * if pos c₀.1 c₀.2 < len c c₀.1 then h c c₀.1 else 0)) else 0 with hZ
  -- a single ballot
  have h₁ : ∀ v : Voter k F n, ∑ c : Team k, ω c.1 * pollUtil e len h pos c.1 c.2 v
      (.inl ⟨c₀, x₀⟩) ≤ if v.2.1 c₀ = x₀ then Z v.1.1 else 0 := by
    intro v
    by_cases hv : Shows c₀ x₀ v
    · obtain ⟨hs, hx⟩ := hv
      have hkey : pollKey pos k F n v (.inl ⟨c₀, x₀⟩) = pos c₀.1 c₀.2 := by
        simp [pollKey, hs, hx]
      rw [if_pos hx, hZ]
      simp only [hs, if_true]
      have h₂ : ∀ c : Team k, ω c.1 * pollUtil e len h pos c.1 c.2 v (.inl ⟨c₀, x₀⟩) ≤
          (if v.2.1 c.1 = c.2 then (if c.1.1 = v.1.1 then
            (if pos c₀.1 c₀.2 < pos c.1.1 c.1.2 + 1 then ω c.1 * e c.1 else 0) else 0) else 0) +
          ω c.1 * (if pos c₀.1 c₀.2 < len c.1 v.1.1 then h c.1 v.1.1 else 0) := by
        intro c
        have h₃ : 0 ≤ ω c.1 * (if pos c₀.1 c₀.2 < len c.1 v.1.1 then h c.1 v.1.1 else 0) :=
          mul_nonneg (hω _) (by split_ifs; exacts [hh _ _, le_rfl])
        by_cases hc : Shows c.1 c.2 v
        · have hc' := hc
          obtain ⟨h₄, h₅⟩ := hc'
          rw [pollUtil, if_pos hc, hkey, if_pos h₅, if_pos h₄]
          have : ω c.1 * (if pos c₀.1 c₀.2 < pos c.1.1 c.1.2 + 1 then e c.1 else 0) =
              if pos c₀.1 c₀.2 < pos c.1.1 c.1.2 + 1 then ω c.1 * e c.1 else 0 := by
            split_ifs <;> simp
          linarith
        · rw [pollUtil, if_neg hc, hkey]
          refine le_add_of_nonneg_left ?_
          split_ifs
          exacts [mul_nonneg (hω _) (he _), le_rfl, le_rfl, le_rfl]
      refine (Finset.sum_le_sum fun c _ => h₂ c).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_sigma]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Fintype.sum_sigma, Finset.sum_eq_single c₀.1]
        · simp only [hs, if_true]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
          rw [Nat.lt_succ_iff, (hpos c₀.1).le_iff_le]
        · intro s _ hs'
          have : ¬ s = v.1.1 := fun h => hs' (h.trans hs.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_sigma]
        simp
    · have hkey : pollKey pos k F n v (.inl ⟨c₀, x₀⟩) =
          beyond pos F + Fintype.equivFin (Team k) ⟨c₀, x₀⟩ := if_neg hv
      have h₂ : ∀ c : Team k, ω c.1 * pollUtil e len h pos c.1 c.2 v (.inl ⟨c₀, x₀⟩) = 0 := by
        intro c
        have h₃ := (hlen c.1 v.1.1).trans (le_beyond (pos := pos) v.1.1)
        have h₄ := pos_lt_beyond (pos := pos) (F := F) c.1.1 c.1.2
        have h₅ : ¬ beyond pos F + (Fintype.equivFin (Team k) ⟨c₀, x₀⟩ : ℕ) < pos c.1.1 c.1.2 + 1 := by
          omega
        have h₆ : ¬ beyond pos F + (Fintype.equivFin (Team k) ⟨c₀, x₀⟩ : ℕ) < len c.1 v.1.1 := by
          omega
        rw [pollUtil, hkey, if_neg h₅, if_neg h₆, ite_self, mul_zero]
      rw [Finset.sum_congr rfl fun c _ => h₂ c, Finset.sum_const_zero]
      split_ifs with h₄
      · rw [hZ]
        simp only
        rw [if_neg (fun h => hv ⟨h, h₄⟩)]
      · exact le_rfl
  have h₂ : ∑ c : Team k, ω c.1 * ∑ v : Voter k F n, pollUtil e len h pos c.1 c.2 v
      (.inl ⟨c₀, x₀⟩) = ∑ v : Voter k F n, ∑ c : Team k, ω c.1 *
        pollUtil e len h pos c.1 c.2 v (.inl ⟨c₀, x₀⟩) := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm
  rw [h₂]
  refine (Finset.sum_le_sum fun v _ => h₁ v).trans ?_
  rw [sum_chosen hk c₀ x₀ Z, div_le_iff₀ hkp, sum_type Z, card_voter]
  have h₃ : ∑ s, (n s : ℝ) * Z s = (∑ s, (n s : ℝ)) * (π c₀.1 * Z c₀.1) := by
    rw [Finset.sum_eq_single c₀.1]
    · rw [← hπ c₀.1]; ring
    · intro s _ hs; simp [hZ, Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h₄ : π c₀.1 * Z c₀.1 ≤ B * k c₀ := by
    refine le_trans (le_of_eq ?_) (hB c₀)
    simp [hZ]
  rw [h₃]
  have h₅ : (0:ℝ) ≤ (∑ s, (n s : ℝ)) * (Fintype.card ((c : Slot r) → Fin (k c)) *
      Fintype.card (Equiv.Perm (Fin F))) := by positivity
  have := mul_le_mul_of_nonneg_left h₄ h₅
  linarith

/-- What one filler collects over all comparisons. -/
theorem sum_filler (hk : ∀ c, 0 < k c) {π : S → ℝ} (hπ : ∀ s, π s * ∑ s, (n s : ℝ) = n s)
    (hlen : ∀ c s, len c s ≤ F) (hposF : ∀ s i, pos s i < F) (he : ∀ c, 0 ≤ e c)
    (hh : ∀ c s, 0 ≤ h c s) (hpos : ∀ s, StrictMono (pos s)) {ω : Slot r → ℝ}
    (hω : ∀ c, 0 ≤ ω c) {B : ℝ}
    (hB : ∑ c : Slot r, ω c * (π c.1 * (e c * (pos c.1 c.2 + 1)) +
      k c * ∑ s, π s * (h c s * len c s)) ≤ B * F) (z : Fin F) :
    ∑ c : Team k, ω c.1 * ∑ v : Voter k F n, pollUtil e len h pos c.1 c.2 v (.inr z) ≤
        Fintype.card (Voter k F n) * B := by
  have hFp : (0:ℝ) < F := by exact_mod_cast Fin.pos z
  -- all fillers collect the same
  have h₁ : ∀ (c : Slot r) (x : Fin (k c)) (y : Fin F),
      ∑ v : Voter k F n, pollUtil e len h pos c x v (.inr y) =
        ∑ v : Voter k F n, pollUtil e len h pos c x v (.inr z) := by
    intro c x y
    refine Fintype.sum_equiv ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
      (Equiv.mulRight (Equiv.swap z y)))) _ _ fun v => ?_
    simp only [pollUtil, pollKey, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rfl
  have h₂ : ∀ (c : Slot r) (x : Fin (k c)), F * ∑ v : Voter k F n,
      pollUtil e len h pos c x v (.inr z) ≤ ∑ v : Voter k F n,
        ((if v.2.1 c = x then (if c.1 = v.1.1 then e c * (pos c.1 c.2 + 1) else 0) else 0) +
          h c v.1.1 * len c v.1.1) := by
    intro c x
    have h₃ : F * ∑ v : Voter k F n, pollUtil e len h pos c x v (.inr z) =
        ∑ v : Voter k F n, ∑ y : Fin F, pollUtil e len h pos c x v (.inr y) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => h₁ c x y]
      simp
    rw [h₃]
    refine Finset.sum_le_sum fun v _ => ?_
    have h₄ : ∑ y : Fin F, pollUtil e len h pos c x v (.inr y) ≤
        ∑ a, pollUtil e len h pos c x v a := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => pollUtil_nonneg he hh _ _ _ _)
    refine h₄.trans ?_
    by_cases hv : Shows c x v
    · have hv' := hv
      obtain ⟨h₅, h₆⟩ := hv'
      simp only [pollUtil, if_pos hv]
      rw [sum_below, card_poll hpos v (hposF _ _), if_pos h₆, if_pos h₅]
      have := mul_nonneg (hh c v.1.1) (Nat.cast_nonneg (α := ℝ) (len c v.1.1))
      push_cast
      linarith
    · simp only [pollUtil, if_neg hv]
      rw [sum_below, card_poll hpos v (hlen _ _), mul_comm]
      refine le_add_of_nonneg_left ?_
      split_ifs
      exacts [mul_nonneg (he _) (by positivity), le_rfl, le_rfl]
  set N : ℝ := (Fintype.card (Voter k F n) : ℝ) with hN
  have h₃ : ∀ (c : Slot r) (x : Fin (k c)), F * ∑ v : Voter k F n,
      pollUtil e len h pos c x v (.inr z) ≤
        N * (π c.1 * (e c * (pos c.1 c.2 + 1)) / k c + ∑ s, π s * (h c s * len c s)) := by
    intro c x
    refine (h₂ c x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, sum_chosen hk c x fun s =>
      if c.1 = s then e c * (pos c.1 c.2 + 1) else 0,
      sum_type fun s => if c.1 = s then e c * (pos c.1 c.2 + 1) else 0,
      sum_type fun s => h c s * len c s, hN, card_voter]
    have h₄ : ∑ s, (n s : ℝ) * (if c.1 = s then e c * (pos c.1 c.2 + 1) else 0) =
        (∑ s, (n s : ℝ)) * (π c.1 * (e c * (pos c.1 c.2 + 1))) := by
      rw [← mul_assoc, mul_comm (∑ s, (n s : ℝ)), hπ c.1]
      simp
    have h₅ : ∑ s, (n s : ℝ) * (h c s * len c s) =
        (∑ s, (n s : ℝ)) * ∑ s, π s * (h c s * len c s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hπ s]; ring
    rw [h₄, h₅]
    ring
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have h₄ : F * ∑ c : Team k, ω c.1 * ∑ v : Voter k F n, pollUtil e len h pos c.1 c.2 v (.inr z) ≤
      N * (B * F) := by
    have h₅ : F * ∑ c : Team k, ω c.1 * ∑ v : Voter k F n,
        pollUtil e len h pos c.1 c.2 v (.inr z) ≤
        ∑ c : Team k, ω c.1 * (N * (π c.1.1 * (e c.1 * (pos c.1.1 c.1.2 + 1)) / k c.1 +
          ∑ s, π s * (h c.1 s * len c.1 s))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have := mul_le_mul_of_nonneg_left (h₃ c.1 c.2) (hω c.1)
      linarith
    refine h₅.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hB hN₀))
    · rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hkp : (k c : ℝ) ≠ 0 := by exact_mod_cast (hk c).ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  refine le_of_mul_le_mul_left ?_ hFp
  linarith

end

/-- **Typed candidate groups.** Type `s` of the ballots has frequency `π s` and shows one member of
the group `(s, i)` at rank `pos s i`. The comparison for a member of group `c` has weight `ω c`,
target `d c`, height `e c` on the ballots that show the member, and a prefix of length `len c s`
and height `h c s` on every other ballot of type `s`. If no candidate collects more than `B` in the
weighted sum, there is one profile on which every lottery fails some comparison by the factor
`(∑ ω d π e) / B`. -/
theorem typed_groups {S : Type*} [Fintype S] [DecidableEq S] {r : S → ℕ}
    {pos : ∀ s, Fin (r s) → ℕ} {k : (s : S) × Fin (r s) → ℕ} {F : ℕ} {n : S → ℕ}
    (hm : ∑ c, k c + F = m) (hF : 0 < F) (hk : ∀ c, 0 < k c) (hn : 0 < ∑ s, n s) {π : S → ℝ}
    (hπ : ∀ s, π s * ∑ s, (n s : ℝ) = n s) (hpos : ∀ s, StrictMono (pos s))
    (hposF : ∀ s i, pos s i < F) {D : Slot r → Domain m} {e d ω : Slot r → ℝ}
    {len : Slot r → S → ℕ} {h : Slot r → S → ℝ} (he : ∀ c, 0 ≤ e c) (hd : ∀ c, 0 ≤ d c)
    (hω : ∀ c, 0 ≤ ω c) (hh : ∀ c s, 0 ≤ h c s) (hlen : ∀ c s, len c s ≤ F)
    (hD : ∀ c, Flat (D c) (pos c.1 c.2 + 1) (e c)) (hD' : ∀ c s, Flat (D c) (len c s) (h c s))
    {B : ℝ} (hB₀ : 0 < B)
    (hB : ∀ c₀ : Slot r, π c₀.1 * (∑ j with c₀.2 ≤ j, ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩ +
      ∑ c, k c * (ω c * if pos c₀.1 c₀.2 < len c c₀.1 then h c c₀.1 else 0)) ≤ B * k c₀)
    (hB' : ∑ c : Slot r, ω c * (π c.1 * (e c * (pos c.1 c.2 + 1)) +
      k c * ∑ s, π s * (h c s * len c s)) ≤ B * F)
    (hS : 0 < ∑ c, ω c * (d c * (π c.1 * e c))) :
    ∃ (N : ℕ) (_ : 0 < N) (P : Profile N m), ∀ p : Fin m → ℝ, Lottery p →
      ∃ c, ∃ u : Fin N → Util m, Admissible (D c) P u ∧ ∃ a,
        (∑ c, ω c * (d c * (π c.1 * e c))) / B * expected p u ≤ d c * welfare u a ∧
          0 < welfare u a := by
  classical
  have hcard : Fintype.card (Person k F) = m := by simp [Person, Team, hm]
  let E : Person k F ≃ Fin m := Fintype.equivFinOfCardEq hcard
  have : ∀ c, Nonempty (Fin (k c)) := fun c => ⟨⟨0, hk c⟩⟩
  obtain ⟨s₀, i₀⟩ : Nonempty ((s : S) × Fin (n s)) := by
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn.ne'
    exact ⟨s, ⟨0, Nat.pos_of_ne_zero hs⟩⟩
  have : Nonempty (Voter k F n) := ⟨(⟨s₀, i₀⟩, fun c => ⟨0, hk c⟩, Equiv.refl _)⟩
  obtain ⟨N, hN, P, _, hP⟩ := profile_of_keys E (pollKey pos k F n) (pollKey_injective hpos)
  have hcN : 0 < Fintype.card (Voter k F n) := Fintype.card_pos
  set M : ℝ := (Fintype.card (Voter k F n) : ℝ) with hM
  have hMp : 0 < M := by rw [hM]; exact_mod_cast hcN
  refine ⟨N, hN, P, fun p hp => ?_⟩
  let W : Team k → Person k F → ℝ := fun c a => ∑ v : Voter k F n, pollUtil e len h pos c.1 c.2 v a
  have hU := fun (c : Slot r) (x : Fin (k c)) (v : Voter k F n) (a : Person k F) =>
    pollUtil_nonneg (pos := pos) (len := len) he hh c x v a
  have hW₀ : ∀ c a, 0 ≤ W c a := fun c a => Finset.sum_nonneg fun v _ => hU _ _ _ _
  have hcol : ∀ a, ∑ c : Team k, ω c.1 * W c a ≤ M * B := by
    rintro (a | z)
    · exact sum_member hk hπ hlen he hh hpos hω hB a
    · exact sum_filler hk hπ hlen hposF he hh hpos hω hB' z
  have hq : ∑ a, p (E a) = 1 := by rw [Equiv.sum_comp E p]; exact hp.2
  have hr : ∑ c : Team k, ω c.1 * (d c.1 * W c (.inl c)) =
      M * ∑ c, ω c * (d c * (π c.1 * e c)) := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h₁ : ∀ x : Fin (k c), W ⟨c, x⟩ (.inl ⟨c, x⟩) = M * (π c.1 * e c / k c) :=
      fun x => sum_rival hk hcN hπ hlen c x
    simp only [h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k c : ℝ) ≠ 0 := by exact_mod_cast (hk c).ne'
    field_simp
  obtain ⟨c, hωc, hrc, hc⟩ := exists_comparison (q := fun a => p (E a)) (fun a => hp.1 _) hq
    (ω := fun c : Team k => ω c.1) (fun c => hω _) (W := W) hW₀
    (r := fun c => d c.1 * W c (.inl c)) (B := M * B) (mul_pos hMp hS) (mul_pos hMp hB₀)
    hcol hr (fun c => mul_nonneg (hd _) (hW₀ _ _))
  have _ := hF
  obtain ⟨w, hw, hwel⟩ := hP (D c.1) (pollUtil e len h pos c.1 c.2) (by
      intro v
      by_cases hv : Shows c.1 c.2 v
      · have := hD c.1 ((Finset.univ.filter fun a => pollKey pos k F n v a <
          pos c.1.1 c.1.2 + 1).map E.toEmbedding)
          (by rw [Finset.card_map, card_poll hpos v (hposF _ _)])
        refine (congrArg (· ∈ D c.1) (funext fun a => ?_)).mp this
        simp only [pollUtil, if_pos hv, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ,
          true_and]
      · have := hD' c.1 v.1.1 ((Finset.univ.filter fun a => pollKey pos k F n v a <
          len c.1 v.1.1).map E.toEmbedding)
          (by rw [Finset.card_map, card_poll hpos v (hlen _ _)])
        refine (congrArg (· ∈ D c.1) (funext fun a => ?_)).mp this
        simp only [pollUtil, if_neg hv, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ,
          true_and]) (hU c.1 c.2) (by
      intro v a b hab
      unfold pollUtil
      split_ifs with h₁ h₂ h₃ h₂ h₃ h₂
      · exact le_rfl
      · exact absurd (hab.trans_lt h₂) h₃
      · exact he _
      · exact le_rfl
      · exact le_rfl
      · exact absurd (hab.trans_lt ‹_›) ‹_›
      · exact hh _ _
      · exact le_rfl)
  refine ⟨c.1, w, hw, E (.inl c), ?_, ?_⟩
  · have hexp : expected p w = (∑ a, p (E a) * W c a) / M := by
      unfold expected
      rw [← Equiv.sum_comp E, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by rw [hwel, mul_div_assoc]
    rw [hexp, hwel, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hc) hMp.le
    rw [mul_div_mul_left _ _ hMp.ne']
  · rw [hwel]
    refine div_pos ?_ hMp
    exact pos_of_mul_pos_right (lt_of_lt_of_eq hrc rfl) (hd _)

end Voting

#print axioms Voting.typed_groups
