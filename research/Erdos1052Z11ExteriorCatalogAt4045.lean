import Erdos1052Z11ExteriorCatalogAt4045BaseChecks
import Erdos1052Z11ExteriorCatalogAt4045LinkChecks

namespace OMA.Erdos1052Z11ExteriorCatalogAt4045

open OMA.Erdos1052Z11ExteriorCatalogAt4045Data
  (exteriorFloor4045 exteriorCap4045 exteriorPrimeCatalog4045 exteriorLinkMultipliers4045)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

/-- Every prime with a certified base or smaller predecessor belongs to the catalog. -/
theorem small_exterior_mem_catalog_4045 {T : Finset ℕ} {p : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hFloor : ∀ p ∈ T, exteriorFloor4045 ≤ p ∧ p % 3 = 1)
    (hShape : ∀ p ∈ T, p ≤ exteriorCap4045 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 75 ∧ j ≤ 21 ∧ A ∈ farTwoFreeMultiplierList ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧ ∃ k ∈ exteriorLinkMultipliers4045, p = k * d - 1)) :
    p ∈ T → p ≤ exteriorCap4045 → p ∈ exteriorPrimeCatalog4045 :=
  small_exterior_mem_catalog_4045_of_checks exterior_base_4045_checked exterior_link_4045_checked
    hPrime hFloor hShape

#print axioms small_exterior_mem_catalog_4045

end OMA.Erdos1052Z11ExteriorCatalogAt4045
