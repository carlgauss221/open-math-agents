import Erdos1052Z11ExteriorCatalogAt4041BaseChecks
import Erdos1052Z11ExteriorCatalogAt4041LinkChecks

namespace OMA.Erdos1052Z11ExteriorCatalogAt4041

open OMA.Erdos1052Z11ExteriorCatalog (small_exterior_mem_catalog_of_checks)
open OMA.Erdos1052Z11ExteriorCatalogAt4041Data
  (exteriorFloor4041 exteriorCap4041 exteriorPrimeCatalog4041 exteriorLinkMultipliers4041)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

/-- Every bounded exterior with a base form or smaller predecessor belongs to the catalog. -/
theorem small_exterior_mem_catalog_4041 {T : Finset ℕ} {p : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hFloor : ∀ p ∈ T, exteriorFloor4041 ≤ p ∧ p % 3 = 1)
    (hShape : ∀ p ∈ T, p ≤ exteriorCap4041 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 83 ∧ j ≤ 24 ∧ A ∈ farTwoFreeMultiplierList ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧ ∃ k ∈ exteriorLinkMultipliers4041, p = k * d - 1)) :
    p ∈ T → p ≤ exteriorCap4041 → p ∈ exteriorPrimeCatalog4041 :=
  small_exterior_mem_catalog_of_checks (lo := exteriorFloor4041) (hi := exteriorCap4041)
    (aMax := 83) (jMax := 24)
    (multipliers := farTwoFreeMultiplierList) (links := exteriorLinkMultipliers4041)
    (by decide) exterior_tree_to_list_4041 exterior_base_4041_checked exterior_link_4041_checked
    hPrime hFloor hShape

#print axioms small_exterior_mem_catalog_4041

end OMA.Erdos1052Z11ExteriorCatalogAt4041
