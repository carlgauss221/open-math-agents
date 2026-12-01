import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows003 : List (ℕ × ℕ) := [
  (4637, 47), (4639, 29), (4657, 53), (4723, 29), (4751, 29),
  (4787, 53), (4793, 29), (4831, 137), (4937, 73), (5009, 73),
  (5021, 53), (5059, 29), (5077, 1993), (5081, 73), (5099, 53),
  (5101, 29), (5153, 73), (5171, 29), (5179, 293), (5189, 47),
  (5209, 103), (5227, 29), (5233, 223), (5279, 719), (5297, 29),
  (5333, 53), (5521, 29), (5557, 47), (5639, 521), (5657, 73),
  (5701, 233), (5711, 1493), (5801, 29), (5821, 103), (5851, 137)
]

theorem elevenWitnessRows003_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows003) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
