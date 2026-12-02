import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

namespace OMA.Erdos1052Z11FarNineCatalogCompositeEleven

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
  (not_dvd_composite_eleven_of_checked_candidate)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

private theorem far_nine_catalog_composite_eleven_checked :
    farNinePrimeList.all coreOnlyCompositeElevenCheck = true := by
  decide +kernel

/-- The first-nine far catalog contains no prime divisor of a composite-index eleven seed. -/
theorem far_nine_catalog_not_dvd_composite_eleven {p t : ℕ}
    (hp : p.Prime) (hCat : p ∈ farNinePrimeList) (ht : t ∈ compositeElevenHalfIndicesAtTwenty) :
    ¬ p ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨hLo, hHi⟩ := (CoreTree.valid_spec far_nine_prime_tree_valid).2.2 p hCat
  have hFloor : 25364273089539473407 ≤ p :=
    (by decide : (25364273089539473407 : ℕ) ≤ 58922351164924629223).trans hLo
  have hCeiling : p ≤ 10 ^ 45 - 36 :=
    hHi.le.trans (by decide : (18 * 10 ^ 28 : ℕ) ≤ 10 ^ 45 - 36)
  exact not_dvd_composite_eleven_of_checked_candidate hp hFloor hCeiling ht
    (List.all_eq_true.mp far_nine_catalog_composite_eleven_checked p hCat)

#print axioms far_nine_catalog_not_dvd_composite_eleven

end OMA.Erdos1052Z11FarNineCatalogCompositeEleven
