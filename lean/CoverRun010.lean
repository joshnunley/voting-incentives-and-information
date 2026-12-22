import CoverDefs

/-! # Kernel check of the cover: least mass `0`, greatest mass `4 - r`, all masses -/

namespace Three.Cert

theorem run010 : ∀ a < 12, slab false true false a = true := by decide +kernel

end Three.Cert
