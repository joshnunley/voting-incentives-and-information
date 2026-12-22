import CoverDefs

/-! # Kernel check of the cover: least mass `0`, greatest mass `4 + v`, all masses -/

namespace Three.Cert

theorem run000 : ∀ a < 12, slab false false false a = true := by decide +kernel

end Three.Cert
