import Erdos1052Z11ExteriorCatalogAt4037BaseChecks
import Erdos1052Z11ExteriorCatalogAt4037LinkChecks

namespace OMA.Erdos1052Z11ExteriorCatalogAt4037

open OMA.Erdos1052Z11ExteriorCatalog (small_exterior_mem_catalog_of_checks_with_sieve)
open OMA.Erdos1052Z11ExteriorCatalogAt4037Data
  (exteriorFloor4037 exteriorCap4037 exteriorSieve4037 exteriorPrimeCatalog4037 exteriorLinkMultipliers4037
   prime_coprime_exterior_sieve4037)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

/-- Every bounded exterior with a base form or smaller predecessor belongs to the catalog. -/
theorem small_exterior_mem_catalog_4037 {T : Finset ℕ} {p : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hFloor : ∀ p ∈ T, exteriorFloor4037 ≤ p ∧ p % 3 = 1)
    (hShape : ∀ p ∈ T, p ≤ exteriorCap4037 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 90 ∧ j ≤ 26 ∧ A ∈ farTwoFreeMultiplierList ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧ ∃ k ∈ exteriorLinkMultipliers4037, p = k * d - 1)) :
    p ∈ T → p ≤ exteriorCap4037 → p ∈ exteriorPrimeCatalog4037 :=
  small_exterior_mem_catalog_of_checks_with_sieve (sieve := exteriorSieve4037)
    (lo := exteriorFloor4037) (hi := exteriorCap4037) (aMax := 90) (jMax := 26)
    (multipliers := farTwoFreeMultiplierList) (links := exteriorLinkMultipliers4037)
    (fun _ hp hlo => prime_coprime_exterior_sieve4037 hp hlo)
    exterior_tree_to_list_4037 exterior_base_4037_checked exterior_link_4037_checked
    hPrime hFloor hShape

#print axioms small_exterior_mem_catalog_4037

end OMA.Erdos1052Z11ExteriorCatalogAt4037
