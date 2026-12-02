import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11UpperBinarySophieData (checkUpperBinarySophieHalf)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def halves06Chunk1 : List ℕ := [16417, 16451, 16481, 16619, 16649, 16747, 16787]

private theorem halves06Chunk1_checked : halves06Chunk1.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves06Chunk2 : List ℕ := [16811, 16979, 16987, 16993, 17011, 17107, 17377]

private theorem halves06Chunk2_checked : halves06Chunk2.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves06Chunk3 : List ℕ := [17401, 17417, 17467, 17483, 17489, 17497, 17579]

private theorem halves06Chunk3_checked : halves06Chunk3.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves06Chunk4 : List ℕ := [17657, 17683, 17707, 17761, 17827, 17881, 17921]

private theorem halves06Chunk4_checked : halves06Chunk4.all checkUpperBinarySophieHalf = true := by
  decide +kernel

def upperBinarySophieHalvesPart06 : List ℕ :=
  halves06Chunk1 ++ halves06Chunk2 ++ halves06Chunk3 ++ halves06Chunk4

theorem upper_binary_sophie_halves_part_06_checked :
    upperBinarySophieHalvesPart06.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalvesPart06, List.all_append,
    halves06Chunk1_checked, halves06Chunk2_checked,
    halves06Chunk3_checked, halves06Chunk4_checked, Bool.and_self]

end OMA.Erdos1052Z11UpperBinarySophieChecks
