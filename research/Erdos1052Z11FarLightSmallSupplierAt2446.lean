import Erdos1052Z11FarLightSmallSupplierAt2446Arithmetic
import Erdos1052Z11FarLightSmallSupplierAt2446Catalogues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLightSmallSupplierAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open private free from Erdos1052Z11Core45FarSieveData

/-- At eleven exponent 2446 the lighter small nonseed cannot have a small seed supplier. -/
theorem far_light_small_supplier_not_dvd_at_2446 {b base t a p x : ℕ}
    (hb : b ∈ partners) (hIdx : (base,t) ∈ lightSeedIndices)
    (haLo : 26 ≤ a) (haHi : a ≤ 83)
    (hpLo : 58922351164924629223 ≤ p) (hpHi : 2 * p ≤ 10 ^ 45 + 1) (hxHi : x ≤ 10 ^ 45)
    (hpMod : p % 3 = 1) (hxMod : x % 3 = 1)
    (hpShape :
      (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 3 ∧
        p + 1 = 2 ^ a * 11 ^ j * ∏ f ∈ F, f) ∨
      (∃ d ∈ farNinePrimeList, ∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 1 ∧
        p + 1 = 2 ^ a * 11 ^ j * d * ∏ f ∈ F, f))
    (hxShape :
      (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 2 ∧
        x + 1 = 2 * 11 ^ j * p * ∏ f ∈ F, f) ∨
      (∃ d ∈ farNinePrimeList, ∃ j : ℕ, x + 1 = 2 * 11 ^ j * p * d))
    (hxOrder : 4 * t ∣ x - 1) :
    ¬ x ∣ base ^ (2 * t) + 1 :=
  far_light_small_supplier_not_dvd_at_2446_of_checks
    light_arithmetic_checked (light_pure_multiplier_checked hb) (light_mixed_multiplier_checked hb)
    (light_coefficient_catalogue_checked hIdx) hb hIdx haLo haHi hpLo hpHi hxHi hpMod hxMod hpShape hxShape hxOrder

#print axioms far_light_small_supplier_not_dvd_at_2446

end OMA.Erdos1052Z11FarLightSmallSupplierAt2446
