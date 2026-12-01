import Erdos1052Z11ExteriorCatalogAt4043BaseChecks
import Erdos1052Z11ExteriorCatalogAt4043LinkChecks

namespace OMA.Erdos1052Z11ExteriorCatalogAt4043

open OMA.Erdos1052Z11ExteriorCatalog (small_exterior_mem_catalog_of_checks)
open OMA.Erdos1052Z11ExteriorCatalogAt4043Data
  (exteriorFloor4043 exteriorCap4043 exteriorPrimeCatalog4043 exteriorLinkMultipliers4043)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

/-- Every bounded exterior with a base form or smaller predecessor belongs to the catalog. -/
theorem small_exterior_mem_catalog_4043 {T : Finset ℕ} {p : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hFloor : ∀ p ∈ T, exteriorFloor4043 ≤ p ∧ p % 3 = 1)
    (hShape : ∀ p ∈ T, p ≤ exteriorCap4043 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 80 ∧ j ≤ 23 ∧ A ∈ farTwoFreeMultiplierList ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧ ∃ k ∈ exteriorLinkMultipliers4043, p = k * d - 1)) :
    p ∈ T → p ≤ exteriorCap4043 → p ∈ exteriorPrimeCatalog4043 :=
  small_exterior_mem_catalog_of_checks (lo := exteriorFloor4043) (hi := exteriorCap4043)
    (aMax := 80) (jMax := 23)
    (multipliers := farTwoFreeMultiplierList) (links := exteriorLinkMultipliers4043)
    (by decide) exterior_tree_to_list_4043 exterior_base_4043_checked exterior_link_4043_checked
    hPrime hFloor hShape

#print axioms small_exterior_mem_catalog_4043

end OMA.Erdos1052Z11ExteriorCatalogAt4043
