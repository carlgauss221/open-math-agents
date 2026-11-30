import Erdos1052Z11FiveLargeElevenWitnessDisjoint
import Erdos1052Z11FiveLargeElevenWindowCounts

namespace OMA.Erdos1052Z11FiveLargeElevenExclusionData

open OMA.Erdos1052Z11FiveLargeElevenWindowCounts (filtered_list_card)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenWitnessRows fiveLargeElevenExcludedByDivisor)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

private def newIndices : List ℕ := fiveLargeElevenWitnessRows.map Prod.fst

private theorem new_indices_data :
    (newIndices.all fun t =>
      decide (t = 587 ∨ 1382 ≤ t ∧ t < 19445 ∧ fastPrimeCheck t = true)) = true := by
  decide +kernel

theorem new_divisor_index_data {t : ℕ} (ht : t ∈ fiveLargeElevenExcludedByDivisor) :
    t = 587 ∨ 1382 ≤ t ∧ t < 19445 ∧ t.Prime := by
  have htList : t ∈ newIndices := List.mem_toFinset.mp ht
  rcases of_decide_eq_true (List.all_eq_true.mp new_indices_data t htList) with h587 | hData
  · exact Or.inl h587
  · obtain ⟨htLo, htHi, htCheck⟩ := hData
    have htUpper : t < 20538 := htHi.trans (by decide)
    exact Or.inr ⟨htLo, htHi, (fast_prime_check_iff htLo htUpper).mp htCheck⟩

private def allExcludedIndices : List ℕ := 521 :: newIndices

private theorem excluded_filtered_card (H : ℕ) :
    ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < H)).card =
      (allExcludedIndices.filter (fun t => decide (t < H))).length := by
  have hChain : allExcludedIndices.IsChain (· < ·) := by decide +kernel
  have hFinset : allExcludedIndices.toFinset = insert 521 fiveLargeElevenExcludedByDivisor := by
    rw [allExcludedIndices, List.toFinset_cons]
    rfl
  rw [← hFinset]
  exact filtered_list_card ((List.isChain_iff_pairwise.mp hChain).imp Nat.ne_of_lt) _

theorem excluded_eleven_window_card_19445 :
    ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < 19445)).card = 177 :=
  (excluded_filtered_card 19445).trans (by decide +kernel)

theorem excluded_eleven_window_card_16091 :
    ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < 16091)).card = 150 :=
  (excluded_filtered_card 16091).trans (by decide +kernel)

end OMA.Erdos1052Z11FiveLargeElevenExclusionData
