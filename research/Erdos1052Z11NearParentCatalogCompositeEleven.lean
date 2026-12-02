import Erdos1052Z11NearLastSmallParentProducts
import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

namespace OMA.Erdos1052Z11NearParentCatalogCompositeEleven

open OMA.Erdos1052Z11NearLastSmallParentProducts (lastSmallParentList)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness (not_dvd_composite_eleven_of_checked_candidate)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem parent_catalog_checked :
    lastSmallParentList.all (fun p =>
      decide (25364273089539473407 ≤ p ∧ p ≤ 10 ^ 45 - 36) && coreOnlyCompositeElevenCheck p) = true := by
  decide +kernel

/-- Every prime in the near parent catalog misses the eleven seeds for the
twenty-exterior composite half-indices. -/
theorem near_parent_catalog_not_dvd_composite_eleven {p t : ℕ} (hp : p.Prime)
    (hCatalog : p ∈ lastSmallParentList) (ht : t ∈ compositeElevenHalfIndicesAtTwenty) :
    ¬ p ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨hRange,hCheck⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp parent_catalog_checked p hCatalog)
  obtain ⟨hLo,hHi⟩ : 25364273089539473407 ≤ p ∧ p ≤ 10 ^ 45 - 36 := of_decide_eq_true hRange
  exact not_dvd_composite_eleven_of_checked_candidate hp hLo hHi ht hCheck

#print axioms near_parent_catalog_not_dvd_composite_eleven

end OMA.Erdos1052Z11NearParentCatalogCompositeEleven
