import Erdos1052Z11NearElevenWitnessPage0
import Erdos1052Z11NearElevenWitnessPage1
import Erdos1052Z11NearElevenWitnessPage2
import Erdos1052Z11NearElevenWitnessPage3
import Erdos1052Z11NearElevenWitnessPage4
import Erdos1052Z11NearElevenWitnessPage5
import Erdos1052Z11FastPrimeCheck20538

namespace OMA.Erdos1052Z11NearElevenWitnessCardinality

open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- The indices of the verified new witnesses. -/
def upperWitnessRows : List (ℕ × ℕ) :=
  OMA.Erdos1052Z11NearElevenWitnessPage0.rows ++
  OMA.Erdos1052Z11NearElevenWitnessPage1.rows ++
  OMA.Erdos1052Z11NearElevenWitnessPage2.rows ++
  OMA.Erdos1052Z11NearElevenWitnessPage3.rows ++
  OMA.Erdos1052Z11NearElevenWitnessPage4.rows ++
  OMA.Erdos1052Z11NearElevenWitnessPage5.rows

private def upperIndicesList : List ℕ := upperWitnessRows.map Prod.fst

def upperWitnessIndices : Finset ℕ := upperIndicesList.toFinset

private theorem upper_indices_length : upperIndicesList.length = 1082 := by
  decide +kernel

private theorem upper_indices_chain : upperIndicesList.IsChain (· < ·) := by
  decide +kernel

private theorem upper_indices_prime :
    (upperIndicesList.all fun t => decide (1382 ≤ t ∧ t < 20538 ∧ fastPrimeCheck t = true)) = true := by
  decide +kernel

theorem upper_witness_index_count : upperWitnessIndices.card = 1082 := by
  have hPairwise : upperIndicesList.Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp upper_indices_chain
  have hNodup : upperIndicesList.Nodup := hPairwise.imp (fun h => Nat.ne_of_lt h)
  exact (List.toFinset_card_of_nodup hNodup).trans upper_indices_length

theorem upper_witness_indices_subset :
    upperWitnessIndices ⊆ ((Finset.Ico 1382 20538).filter Nat.Prime) := by
  intro t ht
  have htList : t ∈ upperIndicesList := List.mem_toFinset.mp ht
  have hCheck := List.all_eq_true.mp upper_indices_prime t htList
  obtain ⟨hLo, hHi, hFast⟩ := of_decide_eq_true hCheck
  have hPrime := (fast_prime_check_iff hLo hHi).mp hFast
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hLo, hHi⟩, hPrime⟩

theorem upper_complement_card
    (hPrimeCount : ((Finset.Ico 1382 20538).filter Nat.Prime).card = 2096) :
    (((Finset.Ico 1382 20538).filter Nat.Prime) \ upperWitnessIndices).card = 1014 := by
  rw [Finset.card_sdiff_of_subset upper_witness_indices_subset, hPrimeCount, upper_witness_index_count]

end OMA.Erdos1052Z11NearElevenWitnessCardinality
