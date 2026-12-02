import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11UpperBinarySophieData (checkUpperBinarySophieHalf)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def halves02Chunk1 : List ℕ := [7817, 7873, 8089, 8171, 8377, 8707, 8803]

private theorem halves02Chunk1_checked : halves02Chunk1.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves02Chunk2 : List ℕ := [8923, 8929, 9041, 9049, 9403, 9419, 9473]

private theorem halves02Chunk2_checked : halves02Chunk2.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves02Chunk3 : List ℕ := [9497, 9539, 9697, 9769, 9817, 9851, 9859]

private theorem halves02Chunk3_checked : halves02Chunk3.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves02Chunk4 : List ℕ := [9907, 10193, 10513, 10529, 10651, 10667, 10889]

private theorem halves02Chunk4_checked : halves02Chunk4.all checkUpperBinarySophieHalf = true := by
  decide +kernel

def upperBinarySophieHalvesPart02 : List ℕ :=
  halves02Chunk1 ++ halves02Chunk2 ++ halves02Chunk3 ++ halves02Chunk4

theorem upper_binary_sophie_halves_part_02_checked :
    upperBinarySophieHalvesPart02.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalvesPart02, List.all_append,
    halves02Chunk1_checked, halves02Chunk2_checked,
    halves02Chunk3_checked, halves02Chunk4_checked, Bool.and_self]

end OMA.Erdos1052Z11UpperBinarySophieChecks
