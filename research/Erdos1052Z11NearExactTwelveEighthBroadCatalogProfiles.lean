import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthList)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport (eighthSeedCoreMultiplierList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem w_core_profile0 :
    wRowsForProfile sharedWCoreRows 0 = eighthSeedCoreMultiplierList 57541523965341613 25364273089539473407 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_prior_profile0 :
    wRowsForProfile sharedWPriorRows 0 = beforeEighthList 57541523965341613 25364273089539473407 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_mixed_profile0 :
    (wMixedMultipliers 57541523965341613 25364273089539473407).all (wRowsForProfile sharedWMixedRows 0).contains = true := by
  decide +kernel

private theorem w_core_profile1 :
    wRowsForProfile sharedWCoreRows 1 = eighthSeedCoreMultiplierList 57541523965341613 40509232342592651263 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_prior_profile1 :
    wRowsForProfile sharedWPriorRows 1 = beforeEighthList 57541523965341613 40509232342592651263 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_mixed_profile1 :
    (wMixedMultipliers 57541523965341613 40509232342592651263).all (wRowsForProfile sharedWMixedRows 1).contains = true := by
  decide +kernel

private theorem w_core_profile2 :
    wRowsForProfile sharedWCoreRows 2 = eighthSeedCoreMultiplierList 57541523968855453 25364273089539473407 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_prior_profile2 :
    wRowsForProfile sharedWPriorRows 2 = beforeEighthList 57541523968855453 25364273089539473407 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_mixed_profile2 :
    (wMixedMultipliers 57541523968855453 25364273089539473407).all (wRowsForProfile sharedWMixedRows 2).contains = true := by
  decide +kernel

private theorem w_core_profile3 :
    wRowsForProfile sharedWCoreRows 3 = eighthSeedCoreMultiplierList 57541523968855453 40509232342592651263 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_prior_profile3 :
    wRowsForProfile sharedWPriorRows 3 = beforeEighthList 57541523968855453 40509232342592651263 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem w_mixed_profile3 :
    (wMixedMultipliers 57541523968855453 40509232342592651263).all (wRowsForProfile sharedWMixedRows 3).contains = true := by
  decide +kernel

theorem w_profile_rows {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∃ i, i < 4 ∧ wProfileTree i = WTree b c ∧
      wRowsForProfile sharedWCoreRows i = eighthSeedCoreMultiplierList b c ∧
      wRowsForProfile sharedWPriorRows i = beforeEighthList b c ∧
      (wMixedMultipliers b c).all (wRowsForProfile sharedWMixedRows i).contains = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨0, by decide, rfl, w_core_profile0, w_prior_profile0, w_mixed_profile0⟩
  · exact ⟨1, by decide, rfl, w_core_profile1, w_prior_profile1, w_mixed_profile1⟩
  · exact ⟨2, by decide, rfl, w_core_profile2, w_prior_profile2, w_mixed_profile2⟩
  · exact ⟨3, by decide, rfl, w_core_profile3, w_prior_profile3, w_mixed_profile3⟩

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
