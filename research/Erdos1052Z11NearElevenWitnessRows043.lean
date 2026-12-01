import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows043 : List (ℕ × ℕ) := [
  (52667, 139), (52709, 73), (52721, 7451), (52727, 1663), (52757, 29),
  (52883, 29), (52901, 8233), (52937, 47), (52951, 5261), (52957, 307),
  (52967, 29), (52973, 283), (52981, 29), (53017, 53), (53047, 103),
  (53051, 29), (53077, 137), (53089, 521), (53093, 29), (53147, 53),
  (53173, 53), (53189, 607), (53233, 29), (53353, 103), (53401, 29),
  (53407, 53), (53453, 1231), (53507, 149), (53569, 29), (53591, 619),
  (53611, 29), (53639, 29), (53717, 73), (53773, 227), (53819, 283)
]

theorem elevenWitnessRows043_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows043) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
