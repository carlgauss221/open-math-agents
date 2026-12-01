import Erdos1052Z11ExteriorCatalogAt4039BaseChecks
import Erdos1052Z11ExteriorCatalogAt4039LinkChecks

namespace OMA.Erdos1052Z11ExteriorCatalogAt4039

open OMA.Erdos1052Z11ExteriorCatalog (small_exterior_mem_catalog_of_checks_with_sieve)
open OMA.Erdos1052Z11ExteriorCatalogAt4039Data
  (exteriorFloor4039 exteriorCap4039 exteriorSieve4039 exteriorPrimeCatalog4039 exteriorLinkMultipliers4039
   prime_coprime_exterior_sieve4039)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

/-- Every bounded exterior with a base form or smaller predecessor belongs to the catalog. -/
theorem small_exterior_mem_catalog_4039 {T : Finset ℕ} {p : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hFloor : ∀ p ∈ T, exteriorFloor4039 ≤ p ∧ p % 3 = 1)
    (hShape : ∀ p ∈ T, p ≤ exteriorCap4039 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 88 ∧ j ≤ 25 ∧ A ∈ farTwoFreeMultiplierList ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧ ∃ k ∈ exteriorLinkMultipliers4039, p = k * d - 1)) :
    p ∈ T → p ≤ exteriorCap4039 → p ∈ exteriorPrimeCatalog4039 :=
  small_exterior_mem_catalog_of_checks_with_sieve (sieve := exteriorSieve4039)
    (lo := exteriorFloor4039) (hi := exteriorCap4039) (aMax := 88) (jMax := 25)
    (multipliers := farTwoFreeMultiplierList) (links := exteriorLinkMultipliers4039)
    (fun _ hp hlo => prime_coprime_exterior_sieve4039 hp hlo)
    exterior_tree_to_list_4039 exterior_base_4039_checked exterior_link_4039_checked
    hPrime hFloor hShape

#print axioms small_exterior_mem_catalog_4039

end OMA.Erdos1052Z11ExteriorCatalogAt4039
