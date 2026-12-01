import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows019 : List (ℕ × ℕ) := [
  (24763, 5399), (24781, 53), (24841, 29), (24859, 53), (24877, 47),
  (24917, 73), (24953, 29), (24967, 29), (24979, 167), (25033, 433),
  (25073, 233), (25097, 73), (25121, 29), (25163, 29), (25169, 73),
  (25171, 53), (25219, 29), (25301, 53), (25307, 4463), (25309, 1151),
  (25357, 433), (25373, 29), (25471, 29), (25523, 227), (25537, 137),
  (25561, 53), (25583, 29), (25589, 263), (25643, 167), (25667, 29),
  (25673, 73), (25703, 839), (25741, 61), (25793, 29), (25849, 29)
]

theorem elevenWitnessRows019_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows019) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
