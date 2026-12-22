import CoverDefs

/-! # Kernel check of the cover: least mass `0`, greatest mass `4 - r`, remaining mass -/

namespace Three.Cert

theorem run011 : ∀ a < 12, slab false true true a = true := by decide +kernel

end Three.Cert
