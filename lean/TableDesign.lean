import TableShift

/-! # Placements of active names among fillers

`M` is a type of `K` active names and `Fin F` is a pool of fillers. A pattern shows some of
the active names at prescribed positions near the top. The other active names are cycled
through the last `K` positions and the fillers are cycled through all remaining slots. The
position matrix then depends only on how often each active name is shown. -/

noncomputable section
namespace Voting

/-- Indicator of equality. -/
def ind {α : Type*} [DecidableEq α] (x y : α) : ℕ := if x = y then 1 else 0

theorem ind_self {α : Type*} [DecidableEq α] (x : α) : ind x x = 1 := if_pos rfl
theorem ind_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) : ind x y = 0 := if_neg h
theorem ind_val {n : ℕ} (x y : Fin n) : ind x y = ind (x:ℕ) y := by
  simp only [ind, Fin.ext_iff]

section
variable {M : Type*} [Fintype M] {K F : ℕ}

/-- Positions of the active names: shown names at `ρ`, the others cycled at the bottom. -/
def place [NeZero K] (e : M ≃ Fin K) (ρ : M → ℕ) (sh : M → Prop) [DecidablePred sh] (s : Fin K)
    (c : M) : ℕ := if sh c then ρ c else F + (e c + s : Fin K)

/-- The conditions under which a pattern can be placed. -/
structure Fits (F : ℕ) (ρ : M → ℕ) (sh : M → Prop) : Prop where
  low : ∀ c, sh c → ρ c < F
  sep : ∀ c d, sh c → sh d → ρ c = ρ d → c = d

variable [NeZero K] [NeZero F] (e : M ≃ Fin K) (ρ : M → ℕ)

omit [Fintype M] [NeZero F] in
theorem place_lt {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (c : M) :
    place (F := F) e ρ sh s c < F + K := by
  unfold place
  split_ifs with hc
  · have := h.low c hc; omega
  · have := (e c + s).isLt; omega

omit [Fintype M] [NeZero F] in
theorem place_injective {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) :
    Function.Injective (place (F := F) e ρ sh s) := by
  intro c d hcd
  unfold place at hcd
  split_ifs at hcd with h₁ h₂ h₂
  · exact h.sep c d h₁ h₂ hcd
  · exact absurd (h.low c h₁) (by rw [hcd]; exact not_lt.mpr (Nat.le_add_right _ _))
  · exact absurd (h.low d h₂) (by rw [← hcd]; exact not_lt.mpr (Nat.le_add_right _ _))
  · have : (e c + s : Fin K) = e d + s := Fin.ext (by omega)
    exact e.injective (add_right_cancel this)

/-- Positions of the active names as elements of `Fin (F + K)`. -/
def slot {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (c : M) : Fin (F + K) :=
  ⟨place e ρ sh s c, place_lt e ρ h s c⟩

omit [Fintype M] [NeZero F] in
theorem slot_injective {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) :
    Function.Injective (slot e ρ h s) :=
  fun _ _ hcd => place_injective e ρ h s (congrArg Fin.val hcd)

omit [NeZero F] in
theorem card_free {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) :
    Fintype.card {p : Fin (F + K) // p ∉ Set.range (slot e ρ h s)} = F := by
  classical
  have h₁ := Fintype.card_subtype_compl fun p => p ∈ Set.range (slot e ρ h s)
  have h₂ : Fintype.card {p // p ∈ Set.range (slot e ρ h s)} = K := by
    rw [← Fintype.card_congr (Equiv.ofInjective _ (slot_injective e ρ h s)),
      Fintype.card_congr e, Fintype.card_fin]
  have h₃ : Fintype.card {p : Fin (F + K) // p ∉ Set.range (slot e ρ h s)} =
      Fintype.card {p : Fin (F + K) // ¬ p ∈ Set.range (slot e ρ h s)} := rfl
  rw [h₃, h₁, Fintype.card_fin, h₂]
  omega

/-- An enumeration of the slots left to the fillers. -/
def free {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) :
    Fin F ≃ {p : Fin (F + K) // p ∉ Set.range (slot e ρ h s)} :=
  Classical.choice (Fintype.card_eq.mp (by rw [card_free e ρ h s, Fintype.card_fin]))

/-- The complete placement for one cyclic position of the hidden names and of the fillers. -/
def arrange {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (u : Fin F) :
    M ⊕ Fin F → Fin (F + K)
  | .inl c => slot e ρ h s c
  | .inr z => free e ρ h s (z + u)

omit [NeZero F] in
theorem arrange_bijective {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K)
    (u : Fin F) : Function.Bijective (arrange e ρ h s u) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
    rw [Fintype.card_sum, Fintype.card_congr e]; simp [add_comm]⟩
  rintro (c | z) (d | w) hcd
  · exact congrArg _ (slot_injective e ρ h s hcd)
  · exact absurd ⟨c, hcd⟩ (free e ρ h s (w + u)).2
  · exact absurd ⟨d, hcd.symm⟩ (free e ρ h s (z + u)).2
  · exact congrArg _ (add_right_cancel ((free e ρ h s).injective (Subtype.ext hcd)))

/-- A name for every candidate. -/
def nameEquiv : M ⊕ Fin F ≃ Fin (F + K) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv)

/-- The ballot of a placement. -/
def design {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (u : Fin F) :
    Ballot (F + K) :=
  (nameEquiv (F := F) e).symm.trans (Equiv.ofBijective _ (arrange_bijective e ρ h s u))

omit [NeZero F] in
theorem design_name {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (u : Fin F)
    (x : M ⊕ Fin F) : design e ρ h s u (nameEquiv e x) = arrange e ρ h s u x := by
  simp [design]

/-- How often an active name reaches position `p` in one cycle, shown or hidden. -/
def reach (K F : ℕ) (x : ℕ) (b : Prop) [Decidable b] (p : ℕ) : ℕ :=
  if b then K * ind x p else if F ≤ p then 1 else 0

omit [Fintype M] [NeZero F] in
/-- Frequency of an active name over the bottom cycle. -/
theorem slot_count {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (c : M) (p : Fin (F + K)) :
    ∑ s : Fin K, ind (slot e ρ h s c) p = reach K F (ρ c) (sh c) p := by
  by_cases hc : sh c
  · have : ∀ s, ind (slot e ρ h s c) p = ind (ρ c) (p:ℕ) := fun s => by
      rw [ind_val]; simp [slot, place, hc]
    simp only [this, reach, hc, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · have h₁ : ∀ s, ind (slot e ρ h s c) p = ind (F + ((e c + s : Fin K) : ℕ)) (p:ℕ) := fun s => by
      rw [ind_val]; simp [slot, place, hc]
    simp only [h₁, reach, hc, if_false]
    refine (Equiv.sum_comp (Equiv.addLeft (e c)) fun s : Fin K => ind (F + (s:ℕ)) (p:ℕ)).trans ?_
    split_ifs with hp
    · have hlt : (p:ℕ) - F < K := by have := p.isLt; omega
      rw [Finset.sum_eq_single ⟨p - F, hlt⟩]
      · have : F + ((p:ℕ) - F) = p := by omega
        simp only [this, ind_self]
      · intro s _ hs
        refine ind_ne fun h₂ => hs (Fin.ext ?_)
        simp only; omega
      · simp
    · exact Finset.sum_eq_zero fun s _ => ind_ne (by omega)

/-- Frequency of a filler over its own cycle. -/
theorem free_count {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (z : Fin F)
    (p : Fin (F + K)) :
    ∑ u : Fin F, ind (free e ρ h s (z + u) : Fin (F + K)) p + ∑ c, ind (slot e ρ h s c) p = 1 := by
  classical
  have h₁ : ∑ u : Fin F, ind (free e ρ h s (z + u) : Fin (F + K)) p =
      ∑ q : {p // p ∉ Set.range (slot e ρ h s)}, ind (q : Fin (F + K)) p :=
    (Equiv.sum_comp (Equiv.addLeft z) fun u => ind (free e ρ h s u : Fin (F + K)) p).trans
      (Equiv.sum_comp (free e ρ h s) fun q => ind (q : Fin (F + K)) p)
  rw [h₁]
  by_cases hp : p ∈ Set.range (slot e ρ h s)
  · obtain ⟨c, rfl⟩ := hp
    rw [Finset.sum_eq_zero, Finset.sum_eq_single c]
    · rw [ind_self]
    · intro d _ hd
      exact ind_ne fun hh => hd (slot_injective e ρ h s hh)
    · simp
    · intro q _
      exact ind_ne fun hq => q.2 ⟨c, hq.symm⟩
  · rw [Finset.sum_eq_single ⟨p, hp⟩, Finset.sum_eq_zero, add_zero]
    · rw [ind_self]
    · intro c _
      exact ind_ne fun hc => hp ⟨c, hc⟩
    · intro q _ hq
      exact ind_ne fun hh => hq (Subtype.ext hh)
    · simp

section
variable {T : Type*} [Fintype T]

/-- The family of ballots of a list of patterns. -/
def family {sh : T → M → Prop} [∀ t, DecidablePred (sh t)] (h : ∀ t, Fits F ρ (sh t)) :
    T × Fin K × Fin F → Ballot (F + K) := fun v => design e ρ (h v.1) v.2.1 v.2.2

/-- How often an active name is shown. -/
def shows (sh : T → M → Prop) [∀ t, DecidablePred (sh t)] (c : M) : ℕ :=
  (Finset.univ.filter fun t => sh t c).card

omit [Fintype T] [NeZero F] in
theorem family_apply {sh : T → M → Prop} [∀ t, DecidablePred (sh t)] (h : ∀ t, Fits F ρ (sh t))
    (t : T) (s : Fin K) (u : Fin F) : family e ρ h (t, s, u) = design e ρ (h t) s u := rfl

theorem positions_ind {n : ℕ} {V : Type*} [Fintype V] (P : V → Ballot n) (a j : Fin n) :
    positions P a j = ∑ v, ind (P v a) j := rfl

omit [NeZero F] in
theorem family_active {sh : T → M → Prop} [∀ t, DecidablePred (sh t)] (h : ∀ t, Fits F ρ (sh t))
    (c : M) (p : Fin (F + K)) : positions (family e ρ h) (nameEquiv e (.inl c)) p =
      F * ∑ t, reach K F (ρ c) (sh t c) p := by
  simp only [positions_ind, Fintype.sum_prod_type, family_apply, design_name, arrange, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, slot_count]

theorem family_filler {sh : T → M → Prop} [∀ t, DecidablePred (sh t)] (h : ∀ t, Fits F ρ (sh t))
    (z : Fin F) (p : Fin (F + K)) : positions (family e ρ h) (nameEquiv e (.inr z)) p +
      ∑ c, ∑ t, reach K F (ρ c) (sh t c) p = Fintype.card T * K := by
  have h₁ : ∑ c, ∑ t, reach K F (ρ c) (sh t c) p =
      ∑ t, ∑ s : Fin K, ∑ c, ind (slot e ρ (h t) s c) p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => (slot_count e ρ (h t) c p).symm
  rw [h₁]
  simp only [positions_ind, Fintype.sum_prod_type, family_apply, design_name, arrange]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, free_count, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

omit [Fintype M] [NeZero K] [NeZero F] in
/-- A sum of a two-valued function over the patterns sees only the count. -/
theorem sum_reach (sh : T → M → Prop) [∀ t, DecidablePred (sh t)] (c : M) (x p : ℕ) :
    ∑ t, reach K F x (sh t c) p = shows sh c * (K * ind x p) +
      (Fintype.card T - shows sh c) * (if F ≤ p then 1 else 0) := by
  unfold reach shows
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  congr 2
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun t => sh t c]
  omega

/-- The frequencies with which active names are shown determine the position matrix. -/
theorem family_positions {sh sh' : T → M → Prop} [∀ t, DecidablePred (sh t)]
    [∀ t, DecidablePred (sh' t)] (h : ∀ t, Fits F ρ (sh t)) (h' : ∀ t, Fits F ρ (sh' t))
    (hs : ∀ c, shows sh c = shows sh' c) :
    positions (family e ρ h) = positions (family e ρ h') := by
  funext a p
  obtain ⟨x, rfl⟩ := (nameEquiv (F := F) e).surjective a
  rcases x with c | z
  · rw [family_active, family_active, sum_reach, sum_reach, hs]
  · have h₁ := family_filler e ρ h z p
    have h₂ := family_filler e ρ h' z p
    simp only [sum_reach, hs] at h₁ h₂
    omega

end
end
end Voting
