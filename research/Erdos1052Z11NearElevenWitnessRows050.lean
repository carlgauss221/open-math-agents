import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows050 : List (ℕ × ℕ) := [
  (61681, 293), (61703, 29), (61717, 29), (61729, 233), (61819, 103),
  (61861, 47), (61909, 53), (61961, 53), (61967, 3559), (62053, 29),
  (62071, 593), (62119, 293), (62137, 29), (62141, 73), (62171, 2609),
  (62189, 137), (62311, 739)
]

theorem elevenWitnessRows050_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows050) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
