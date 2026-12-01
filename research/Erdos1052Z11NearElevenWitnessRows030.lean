import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows030 : List (ℕ × ℕ) := [
  (37379, 263), (37409, 73), (37441, 29), (37447, 887), (37463, 283),
  (37483, 29), (37489, 521), (37507, 317), (37547, 53), (37567, 29),
  (37589, 73), (37591, 293), (37607, 137), (37619, 47), (37657, 307),
  (37693, 29), (37747, 103), (37781, 53), (37799, 593), (37811, 137),
  (37861, 29), (37871, 367), (37957, 739), (37967, 149), (37991, 179),
  (38083, 137), (38183, 29), (38201, 73), (38237, 73), (38239, 29),
  (38287, 137), (38303, 2777), (38321, 137), (38333, 683), (38351, 29)
]

theorem elevenWitnessRows030_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows030) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
