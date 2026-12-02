import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11UpperBinarySophieData (checkUpperBinarySophieHalf)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def halves05Chunk1 : List ℕ := [14939, 14947, 15017, 15107, 15233, 15289, 15299]

private theorem halves05Chunk1_checked : halves05Chunk1.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves05Chunk2 : List ℕ := [15331, 15401, 15427, 15467, 15497, 15641, 15667]

private theorem halves05Chunk2_checked : halves05Chunk2.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves05Chunk3 : List ℕ := [15739, 15859, 15889, 15937, 16033, 16057, 16067]

private theorem halves05Chunk3_checked : halves05Chunk3.all checkUpperBinarySophieHalf = true := by
  decide +kernel

private def halves05Chunk4 : List ℕ := [16073, 16187, 16193, 16217, 16267, 16363, 16369]

private theorem halves05Chunk4_checked : halves05Chunk4.all checkUpperBinarySophieHalf = true := by
  decide +kernel

def upperBinarySophieHalvesPart05 : List ℕ :=
  halves05Chunk1 ++ halves05Chunk2 ++ halves05Chunk3 ++ halves05Chunk4

theorem upper_binary_sophie_halves_part_05_checked :
    upperBinarySophieHalvesPart05.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalvesPart05, List.all_append,
    halves05Chunk1_checked, halves05Chunk2_checked,
    halves05Chunk3_checked, halves05Chunk4_checked, Bool.and_self]

end OMA.Erdos1052Z11UpperBinarySophieChecks
