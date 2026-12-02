import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11UpperBinarySophieData (checkUpperBinarySophieHalf)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def halves04Chunk1 : List ℕ := [13619, 13633, 13723, 13763, 13841, 13873, 13907]

private theorem halves04Chunk1_checked : halves04Chunk1.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves04Chunk2 : List ℕ := [14057, 14243, 14249, 14251, 14321, 14387, 14401]

private theorem halves04Chunk2_checked : halves04Chunk2.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves04Chunk3 : List ℕ := [14411, 14419, 14449, 14563, 14627, 14657, 14699]

private theorem halves04Chunk3_checked : halves04Chunk3.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves04Chunk4 : List ℕ := [14731, 14737, 14753, 14771, 14779, 14891, 14929]

private theorem halves04Chunk4_checked : halves04Chunk4.all checkUpperBinarySophieHalf = true := by
  decide +kernel

def upperBinarySophieHalvesPart04 : List ℕ :=
  halves04Chunk1 ++ halves04Chunk2 ++ halves04Chunk3 ++ halves04Chunk4

theorem upper_binary_sophie_halves_part_04_checked :
    upperBinarySophieHalvesPart04.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalvesPart04, List.all_append,
    halves04Chunk1_checked, halves04Chunk2_checked,
    halves04Chunk3_checked, halves04Chunk4_checked, Bool.and_self]

end OMA.Erdos1052Z11UpperBinarySophieChecks
