import Erdos1052Z11FarLightSmallSupplierAt2446FirstCatalogue
import Erdos1052Z11FarLightSmallSupplierAt2446SecondCatalogue
import Erdos1052Z11FarLightSmallSupplierAt2446Coefficients2657
import Erdos1052Z11FarLightSmallSupplierAt2446Coefficients2659
import Erdos1052Z11FarLightSmallSupplierAt2446Coefficients1223

namespace OMA.Erdos1052Z11FarLightSmallSupplierAt2446

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

private theorem partner_cases (b : ℕ) (hb : b ∈ partners) :
    b = 57541523965341613 ∨ b = 57541523968855453 :=
  (by decide +kernel : ∀ c ∈ partners, c = 57541523965341613 ∨ c = 57541523968855453) b hb

theorem light_pure_multiplier_checked {b : ℕ} (hb : b ∈ partners) :
    lightPureMultiplierCheck b = true := by
  rcases partner_cases b hb with rfl | rfl
  · exact light_first_pure_multiplier_checked
  · exact light_second_pure_multiplier_checked

theorem light_mixed_multiplier_checked {b : ℕ} (hb : b ∈ partners) :
    lightMixedMultiplierCheck b farNinePrimeList = true := by
  rcases partner_cases b hb with rfl | rfl
  · exact light_first_mixed_multiplier_checked
  · exact light_second_mixed_multiplier_checked

theorem light_coefficient_catalogue_checked {base t : ℕ} (hIdx : (base,t) ∈ lightSeedIndices) :
    lightCoefficientCatalogueCheck t = true := by
  have hCases : t = 2657 ∨ t = 2659 ∨ t = 1223 :=
    (by decide +kernel : ∀ pair ∈ lightSeedIndices, pair.2 = 2657 ∨
      pair.2 = 2659 ∨ pair.2 = 1223) (base,t) hIdx
  rcases hCases with rfl | rfl | rfl
  · exact light_coefficient_catalogue_2657
  · exact light_coefficient_catalogue_2659
  · exact light_coefficient_catalogue_1223

end OMA.Erdos1052Z11FarLightSmallSupplierAt2446
