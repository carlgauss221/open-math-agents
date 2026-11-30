import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11FarLateMultiplierData
import Erdos1052Z11FarLateSourceOrderChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCatalogData
  (farEighthPrimeTree farEighthPrimeList farNineCoreMultiplierList)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open private earlierTable pairTable from Erdos1052Z11EighthSourceSieve
open private far_seven_covered raw_pair_mem from Erdos1052Z11FarLateSourceOrderChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem earlier_tree_checked :
    earlierTable.all farEighthPrimeTree.contains = true := by
  decide +kernel

private theorem source_tree_checked :
    pairTable.all (fun pair => farEighthPrimeTree.contains pair.2) = true := by
  decide +kernel

/-- The common multiplier table includes the multipliers of either far core. -/
theorem far_late_multiplier_mem_union {b M : ℕ} (hb : b ∈ partners)
    (hM : M ∈ farLateCoreMultiplierList b) : M ∈ farNineCoreMultiplierList := by
  have hChecked : ∀ b ∈ partners, ∀ d ∈ farLateCoreMultiplierList b,
      d ∈ farNineCoreMultiplierList := by
    decide +kernel
  exact hChecked b hb M hM

/-- Every candidate for one of the first seven exteriors is in the common list. -/
theorem far_eighth_earlier_candidate_mem {b p : ℕ} (hb : b ∈ partners)
    (hp : p ∈ farSevenExteriorCandidates b) : p ∈ farEighthPrimeList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp earlier_tree_checked p (far_seven_covered hb hp))

/-- Any eighth exterior arising from an earlier exterior factor is in the common list. -/
theorem far_eighth_source_candidate_mem {b d w : ℕ}
    (hp : (d, w) ∈ eighthSourcePairs b) : w ∈ farEighthPrimeList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp source_tree_checked (d, w) (raw_pair_mem hp))

end OMA.Erdos1052Z11FarEighthPrimeCatalog
