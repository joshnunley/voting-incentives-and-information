import CoverDefs

/-! # Kernel check of the cover: least mass `l - r`, greatest mass `4 + v`, remaining mass -/

namespace Three.Cert

theorem run101 : ∀ a < 12, slab true false true a = true := by decide +kernel

end Three.Cert
