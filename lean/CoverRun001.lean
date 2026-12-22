import CoverDefs

/-! # Kernel check of the cover: least mass `0`, greatest mass `4 + v`, remaining mass -/

namespace Three.Cert

theorem run001 : ∀ a < 12, slab false false true a = true := by decide +kernel

end Three.Cert
