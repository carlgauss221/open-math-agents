import Erdos1052Z11NearExactTwelveEighthBroadCatalogMembership
import Erdos1052Z11NearExactTwelveEighthBroadCatalogProfiles
import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedCerts
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCerts

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport (eighthSeedFloor eighthSeedCap)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport (EighthSuccessorSupport)

/-- Every admissible prime below the cutoff is in its profile's sorted eighth catalog. -/
theorem w_tree_mem {b c w : ℕ} {earlier : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hwPrime : w.Prime)
    (hwLo : eighthSeedFloor < w) (hwHi : w < eighthSeedCap)
    (hEarlier : earlier ⊆ beforeEighthTable b c) (hShape : EighthSuccessorSupport b c w earlier) :
    w ∈ (WTree b c).toList := by
  obtain ⟨i,hi,hTree,hCore,hPrior,hMixed⟩ := w_profile_rows hb hc
  apply w_tree_mem_of_row_checks hb hc hwPrime hwLo hwHi hEarlier hShape w_omits_prime
  · intro d hd
    rw [← hCore] at hd
    rw [← hTree]
    exact w_row_check_of_shared hi hd w_core_checked
  · intro d hd
    rw [← hPrior] at hd
    rw [← hTree]
    exact w_row_check_of_shared hi hd w_prior_checked
  · intro d hd f hf hBound
    have hMem : d * f ∈ wMixedMultipliers b c :=
      List.mem_flatMap.mpr ⟨d,hd,List.mem_filterMap.mpr ⟨f,hf,if_pos hBound⟩⟩
    have hChecked := List.all_eq_true.mp hMixed (d * f) hMem
    rw [← hTree]
    exact w_row_check_of_shared hi (List.contains_iff_mem.mp hChecked) w_mixed_checked

/-- The in-range candidate cannot lie in a verified gap of the eighth catalog. -/
theorem w_tree_gap_excludes {b c w i lo hi : ℕ} {earlier : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hwPrime : w.Prime)
    (hwLo : eighthSeedFloor < w) (hwHi : w < eighthSeedCap)
    (hEarlier : earlier ⊆ beforeEighthTable b c) (hShape : EighthSuccessorSupport b c w earlier)
    (hGap : (WTree b c).gapOK i lo hi = true) (hLo : lo < w) : hi < w :=
  CoreTree.gap_excludes (w_tree_valid hb hc) hGap
    (w_tree_mem hb hc hwPrime hwLo hwHi hEarlier hShape) hLo

#print axioms w_tree_mem
#print axioms w_tree_gap_excludes

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
