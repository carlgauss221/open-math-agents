import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11UpperBinarySophieData (checkUpperBinarySophieHalf)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def halves01Chunk1 : List ℕ := [4561, 5081, 5147, 5227, 5323, 5419, 5827]

private theorem halves01Chunk1_checked : halves01Chunk1.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves01Chunk2 : List ℕ := [5939, 6067, 6163, 6299, 6323, 6529, 6553]

private theorem halves01Chunk2_checked : halves01Chunk2.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves01Chunk3 : List ℕ := [6563, 6569, 6619, 6691, 6961, 7211, 7219]

private theorem halves01Chunk3_checked : halves01Chunk3.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves01Chunk4 : List ℕ := [7243, 7321, 7433, 7529, 7561, 7691, 7699]

private theorem halves01Chunk4_checked : halves01Chunk4.all checkUpperBinarySophieHalf = true := by
  decide +kernel

def upperBinarySophieHalvesPart01 : List ℕ :=
  halves01Chunk1 ++ halves01Chunk2 ++ halves01Chunk3 ++ halves01Chunk4

theorem upper_binary_sophie_halves_part_01_checked :
    upperBinarySophieHalvesPart01.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalvesPart01, List.all_append,
    halves01Chunk1_checked, halves01Chunk2_checked,
    halves01Chunk3_checked, halves01Chunk4_checked, Bool.and_self]

end OMA.Erdos1052Z11UpperBinarySophieChecks
