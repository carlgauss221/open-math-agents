import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11UpperBinarySophieData (checkUpperBinarySophieHalf)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def halves03Chunk1 : List ℕ := [10891, 10979, 11027, 11321, 11939, 11969, 11971]

private theorem halves03Chunk1_checked : halves03Chunk1.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves03Chunk2 : List ℕ := [12043, 12161, 12203, 12409, 12457, 12539, 12553]

private theorem halves03Chunk2_checked : halves03Chunk2.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves03Chunk3 : List ℕ := [12569, 12713, 12763, 12953, 12979, 13003, 13009]

private theorem halves03Chunk3_checked : halves03Chunk3.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves03Chunk4 : List ℕ := [13033, 13049, 13121, 13163, 13259, 13337, 13457]

private theorem halves03Chunk4_checked : halves03Chunk4.all checkUpperBinarySophieHalf = true := by
  decide +kernel

def upperBinarySophieHalvesPart03 : List ℕ :=
  halves03Chunk1 ++ halves03Chunk2 ++ halves03Chunk3 ++ halves03Chunk4

theorem upper_binary_sophie_halves_part_03_checked :
    upperBinarySophieHalvesPart03.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalvesPart03, List.all_append,
    halves03Chunk1_checked, halves03Chunk2_checked,
    halves03Chunk3_checked, halves03Chunk4_checked, Bool.and_self]

end OMA.Erdos1052Z11UpperBinarySophieChecks
