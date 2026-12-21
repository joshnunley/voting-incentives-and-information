import Contacts

noncomputable section
namespace Three.Bellman
open Region

/-- The positive and odd extensions are defined on all reals; ballots
need them only up to absolute margin four. -/
def parent (e x : ℝ) :=
  solution e (min x 1.1) + 0.65*max 0 (min x 2-1.1)

def rule (e x : ℝ) := if x < 0 then -parent e (-x) else parent e x

variable {P : ℝ → ℝ} {e x y : ℝ}

theorem parent_eq (e : ℝ) (hx : Domain x) : parent e x = solution e x := by
  unfold parent
  rw [min_eq_left hx.2,min_eq_left (by linarith only [hx.2]),
    max_eq_left (sub_nonpos.mpr hx.2),mul_zero,add_zero]

theorem rule_eq (e : ℝ) (hx : Domain x) : rule e x = solution e x := by
  rw [rule,if_neg hx.1.not_gt,parent_eq e hx]

theorem parent_inc (hs : rate (solution e) 0 1.1 0 4)
    (hx : 0 ≤ x) (hxy : x ≤ y) : parent e x ≤ parent e y := by
  have hh := (hs (min x 1.1) (min y 1.1)
    ⟨le_min hx (by norm_num),min_le_right _ _⟩
    ⟨le_min (hx.trans hxy) (by norm_num),min_le_right _ _⟩ (min_le_min_right _ hxy)).1
  rw [zero_mul] at hh
  exact add_le_add (sub_nonneg.mp hh) (mul_le_mul_of_nonneg_left
    (max_le_max_left _ (sub_le_sub_right (min_le_min_right _ hxy) _)) (by norm_num))

theorem rule_response (he : Zero e) (hs : rate (solution e) 0 1.1 0 4)
    (hc : solution e 1.1 ≤ 1.863) : Response (4+e) (rule e) := by
  have hz : parent e 0 = 0 := (parent_eq _ at_zero).trans he.2
  have hp (u : ℝ) (hu : 0 ≤ u) : 0 ≤ parent e u :=
    hz ▸ parent_inc hs le_rfl hu
  have hr := bracket_regime he.1
  refine ⟨by linarith only [hr.1],?_,?_,?_⟩
  · intro u
    rcases lt_trichotomy u 0 with h|h|h
    · rw [rule,rule,if_neg (by linarith only [h] : ¬ -u < 0),if_pos h,neg_neg]
    · subst u; simp [rule,hz]
    rw [rule,rule,if_pos (by linarith only [h] : -u < 0),if_neg h.not_gt,neg_neg]
  · intro u v huv
    unfold rule
    split_ifs with h k k
    · exact neg_le_neg (parent_inc hs (by linarith only [k]) (neg_le_neg huv))
    · exact (neg_nonpos.mpr (hp _ (by linarith only [h]))).trans (hp _ (not_lt.mp k))
    · linarith only [h,k,huv]
    exact parent_inc hs (not_lt.mp h) huv
  norm_num [rule,parent,min_def,max_def]
  linarith only [hc,hr.2]

structure Core (P : ℝ → ℝ) : Prop extends Guide P where
  full : Tube P 0 1.1 0 4
  cap : P 1.1 ≤ 1.8629

theorem Core.response (h : Core P) (he : Zero e) : Response (4+e) (rule e) := by
  apply rule_response he (h.full.rates h.toGuide he.1)
  have hc := h.toGuide.close he.1 (show Domain 1.1 from ⟨by norm_num,le_rfl⟩)
  linarith only [h.cap,(abs_le.mp hc).1]

theorem Core.optimum (h : Core P)
    (edges : ∀ e, Zero e → EdgeTests e (rule e)) :
    ∃ e, Zero e ∧ (∀ d, Zero d → d = e) ∧
      (1.5833366626955 < distortion e ∧ distortion e < 1.5833366627000) ∧
      IsGreatest {r | ∀ n : ℕ, 0 < n → Passes n r} (opt e) ∧
      (∀ n : ℕ, 4000 ≤ n → ∀ r : ℝ, Passes n r → r ≤ opt e + 8/(n:ℝ)^2) := by
  have hc := h.toGuide.certificate h.full
  obtain ⟨e,he,hu⟩ := hc.unique
  exact ⟨e,he,hu,enclosure he.1,hc.sharp he (h.response he) (edges e he)⟩

end Three.Bellman
#print axioms Three.Bellman.Core.response
#print axioms Three.Bellman.Core.optimum
