import Erdos1052Z11NineExtendedElevenDivisorDataPart00
import Erdos1052Z11NineExtendedElevenDivisorDataPart01
import Erdos1052Z11NineExtendedElevenDivisorDataPart02
import Erdos1052Z11NineExtendedElevenDivisorDataPart03
import Erdos1052Z11NineExtendedElevenDivisorDataPart04
import Erdos1052Z11NineExtendedElevenDivisorDataPart05
import Erdos1052Z11NineExtendedElevenDivisorDataPart06
import Erdos1052Z11NineExtendedElevenDivisorDataPart07
import Erdos1052Z11NineExtendedElevenDivisorDataPart08
import Erdos1052Z11NineExtendedElevenDivisorDataPart09
import Erdos1052Z11NineExtendedElevenDivisorDataPart10
import Erdos1052Z11NineExtendedElevenDivisorDataPart11

namespace OMA.Erdos1052Z11NineExtendedElevenDivisorData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (near_eleven_wide_prime_index_pass_iff)

private def block_13151_52673 : DivisorBlock 13151 52673 448 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 13151) (mid := 32911) (hi := 52673)
    (m := 224) (n := 224) (check := extendedElevenRowCheck) extendedElevenRowsPart01 extendedElevenRowsPart02 (by decide) (by decide)

private def block_191_52673 : DivisorBlock 191 52673 672 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 13151) (hi := 52673)
    (m := 224) (n := 448) (check := extendedElevenRowCheck) extendedElevenRowsPart00 block_13151_52673 (by decide) (by decide)

private def block_73529_116689 : DivisorBlock 73529 116689 448 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 73529) (mid := 94841) (hi := 116689)
    (m := 224) (n := 224) (check := extendedElevenRowCheck) extendedElevenRowsPart04 extendedElevenRowsPart05 (by decide) (by decide)

private def block_52673_116689 : DivisorBlock 52673 116689 672 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 52673) (mid := 73529) (hi := 116689)
    (m := 224) (n := 448) (check := extendedElevenRowCheck) extendedElevenRowsPart03 block_73529_116689 (by decide) (by decide)

private def block_191_116689 : DivisorBlock 191 116689 1344 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 52673) (hi := 116689)
    (m := 672) (n := 672) (check := extendedElevenRowCheck) block_191_52673 block_52673_116689 (by decide) (by decide)

private def block_136337_183763 : DivisorBlock 136337 183763 448 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 136337) (mid := 159193) (hi := 183763)
    (m := 224) (n := 224) (check := extendedElevenRowCheck) extendedElevenRowsPart07 extendedElevenRowsPart08 (by decide) (by decide)

private def block_116689_183763 : DivisorBlock 116689 183763 672 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 116689) (mid := 136337) (hi := 183763)
    (m := 224) (n := 448) (check := extendedElevenRowCheck) extendedElevenRowsPart06 block_136337_183763 (by decide) (by decide)

private def block_204983_245818 : DivisorBlock 204983 245818 355 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 204983) (mid := 231041) (hi := 245818)
    (m := 224) (n := 131) (check := extendedElevenRowCheck) extendedElevenRowsPart10 extendedElevenRowsPart11 (by decide) (by decide)

private def block_183763_245818 : DivisorBlock 183763 245818 579 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 183763) (mid := 204983) (hi := 245818)
    (m := 224) (n := 355) (check := extendedElevenRowCheck) extendedElevenRowsPart09 block_204983_245818 (by decide) (by decide)

private def block_116689_245818 : DivisorBlock 116689 245818 1251 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 116689) (mid := 183763) (hi := 245818)
    (m := 672) (n := 579) (check := extendedElevenRowCheck) block_116689_183763 block_183763_245818 (by decide) (by decide)

def extendedElevenRows : DivisorBlock 191 245818 2595 extendedElevenRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 116689) (hi := 245818)
    (m := 1344) (n := 1251) (check := extendedElevenRowCheck) block_191_116689 block_116689_245818 (by decide) (by decide)

/-- Prime half-indices with a checked small divisor of the normalized eleven seed. -/
def extendedElevenIndices : Finset ℕ := extendedElevenRows.indices.toFinset

theorem extended_eleven_index_in_window {t : ℕ} (ht : t ∈ extendedElevenIndices) :
    191 ≤ t ∧ t ≤ 245817 ∧ t.Prime := by
  have hIndex : t ∈ extendedElevenRows.rows.map Prod.fst := List.mem_toFinset.mp ht
  obtain ⟨row, hRow, hEq⟩ := List.mem_map.mp hIndex
  obtain ⟨hLo, hHi, hChecked⟩ := extendedElevenRows.checked row hRow
  have hBound : row.1 ≤ 245817 := Nat.le_of_lt_succ hHi
  have hPass := (Bool.and_eq_true_iff.mp hChecked).2
  rw [← hEq]
  exact ⟨hLo, hBound, (near_eleven_wide_prime_index_pass_iff hBound).mp hPass⟩

theorem extended_eleven_indices_card : extendedElevenIndices.card = 2595 := by
  unfold extendedElevenIndices
  rw [List.toFinset_card_of_nodup extendedElevenRows.indices_nodup, extendedElevenRows.indices_length]

#print axioms extendedElevenRows
#print axioms extended_eleven_index_in_window
#print axioms extended_eleven_indices_card

end OMA.Erdos1052Z11NineExtendedElevenDivisorData
