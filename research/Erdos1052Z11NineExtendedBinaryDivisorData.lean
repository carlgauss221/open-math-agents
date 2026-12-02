import Erdos1052Z11NineExtendedBinaryDivisorDataPart00
import Erdos1052Z11NineExtendedBinaryDivisorDataPart01
import Erdos1052Z11NineExtendedBinaryDivisorDataPart02
import Erdos1052Z11NineExtendedBinaryDivisorDataPart03
import Erdos1052Z11NineExtendedBinaryDivisorDataPart04

namespace OMA.Erdos1052Z11NineExtendedBinaryDivisorData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (near_binary_prime_index_pass_iff)

private def block_2503_40939 : DivisorBlock 2503 40939 448 extendedBinaryRowCheck :=
  DivisorBlock.append (lo := 2503) (mid := 23143) (hi := 40939)
    (m := 224) (n := 224) (check := extendedBinaryRowCheck) extendedBinaryRowsPart00 extendedBinaryRowsPart01 (by decide) (by decide)

private def block_57139_106836 : DivisorBlock 57139 106836 438 extendedBinaryRowCheck :=
  DivisorBlock.append (lo := 57139) (mid := 81463) (hi := 106836)
    (m := 224) (n := 214) (check := extendedBinaryRowCheck) extendedBinaryRowsPart03 extendedBinaryRowsPart04 (by decide) (by decide)

private def block_40939_106836 : DivisorBlock 40939 106836 662 extendedBinaryRowCheck :=
  DivisorBlock.append (lo := 40939) (mid := 57139) (hi := 106836)
    (m := 224) (n := 438) (check := extendedBinaryRowCheck) extendedBinaryRowsPart02 block_57139_106836 (by decide) (by decide)

def extendedBinaryRows : DivisorBlock 2503 106836 1110 extendedBinaryRowCheck :=
  DivisorBlock.append (lo := 2503) (mid := 40939) (hi := 106836)
    (m := 448) (n := 662) (check := extendedBinaryRowCheck) block_2503_40939 block_40939_106836 (by decide) (by decide)

/-- Prime half-indices with a checked small divisor of the normalized binary seed. -/
def extendedBinaryIndices : Finset ℕ := extendedBinaryRows.indices.toFinset

theorem extended_binary_index_is_prime {s : ℕ} (hs : s ∈ extendedBinaryIndices) :
    2503 ≤ s ∧ s ≤ 106835 ∧ s.Prime := by
  have hIndex : s ∈ extendedBinaryRows.rows.map Prod.fst := List.mem_toFinset.mp hs
  obtain ⟨row, hRow, hEq⟩ := List.mem_map.mp hIndex
  obtain ⟨hLo, hHi, hChecked⟩ := extendedBinaryRows.checked row hRow
  have hBound : row.1 ≤ 106835 := Nat.le_of_lt_succ hHi
  have hPass := (Bool.and_eq_true_iff.mp hChecked).2
  rw [← hEq]
  exact ⟨hLo, hBound, (near_binary_prime_index_pass_iff hBound).mp hPass⟩

theorem extended_binary_indices_card : extendedBinaryIndices.card = 1110 := by
  unfold extendedBinaryIndices
  rw [List.toFinset_card_of_nodup extendedBinaryRows.indices_nodup, extendedBinaryRows.indices_length]

#print axioms extendedBinaryRows
#print axioms extended_binary_index_is_prime
#print axioms extended_binary_indices_card

end OMA.Erdos1052Z11NineExtendedBinaryDivisorData
