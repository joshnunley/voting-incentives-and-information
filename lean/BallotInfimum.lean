import FeeBounds
noncomputable section
namespace Three.Bellman

def Limited (H : ℝ → ℝ) := ∃ M ≥ 0, Near H 0 M

variable {x y v l M e d c : ℝ} {H G : ℝ → ℝ} {a : Choice}

theorem Limited.below (hh : Limited H) (e : ℝ) (hx : Domain x) :
    BddBelow (candidates e H x) := by
  obtain ⟨M,hm,he⟩ := hh
  refine ⟨-bound e M,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact (abs_le.mp (feeBound e hx hi hm he)).1

theorem Limited.upper (hh : Limited H) (e : ℝ) (hx : Domain x) (ha : valid x a) :
    update e H x ≤ fee e H x a := csInf_le (hh.below e hx) ⟨a,ha,rfl⟩

theorem updateBound (e : ℝ) (hx : Domain x) (hm : 0 ≤ M) (he : Near H 0 M) :
    |update e H x| ≤ bound e M := by
  rw [abs_le]
  constructor
  · apply le_csInf (available _ _ _)
    rintro _ ⟨i,hi,rfl⟩
    exact (abs_le.mp (feeBound e hx hi hm he)).1
  obtain ⟨_,i,hi,rfl⟩ := available e H x
  have hb : Limited H := ⟨M,hm,he⟩
  exact (hb.upper e hx hi).trans (abs_le.mp (feeBound e hx hi hm he)).2

theorem lower_envelope (hh : Limited H) (hx : Domain x)
    (h : ∀ a, valid x a → fee e H x a ≤ fee d G x a + c) :
    update e H x ≤ update d G x + c := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (available _ _ _)
  rintro _ ⟨i,hi,rfl⟩
  exact sub_le_iff_le_add.mpr ((hh.upper e hx hi).trans (h i hi))

theorem envelope (hh : Limited H) (hg : Limited G) (hx : Domain x)
    (h : ∀ a, valid x a → |fee e H x a - fee d G x a| ≤ c) :
    |update e H x - update d G x| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact lower_envelope hh hx (fun a ha => sub_le_iff_le_add'.mp (abs_le.mp (h a ha)).2)
  rw [sub_le_iff_le_add']
  apply lower_envelope hg hx
  intro a ha
  have ht := (abs_le.mp (h a ha)).1
  linarith only [ht]

theorem contract (e : ℝ) (hh : Limited H) (hg : Limited G) (hm : 0 ≤ M) (hn : Near H G M) :
    Near (update e H) (update e G) (0.93*M) := by
  intro x hx
  rw [mul_left_comm]
  exact envelope hh hg hx (fun _ ha => fee_diff e hx ha hm hn)

theorem vary_update (e d : ℝ) (hh : Limited H) :
    Near (update e H) (update d H) (6* |e-d|) := by
  intro x hx
  rw [mul_left_comm]
  exact envelope hh hh hx (fun _ ha => vary H e d hx ha)

end Three.Bellman
#print axioms Three.Bellman.contract
