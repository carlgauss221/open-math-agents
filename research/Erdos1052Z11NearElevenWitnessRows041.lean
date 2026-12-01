import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows041 : List (ℕ × ℕ) := [
  (50417, 53), (50459, 137), (50461, 29), (50503, 29), (50549, 73),
  (50587, 29), (50591, 47), (50599, 53), (50627, 787), (50683, 47),
  (50723, 4409), (50741, 29), (50773, 1009), (50833, 53), (50873, 61),
  (50893, 1993), (50909, 29), (50957, 3853), (50993, 29), (51133, 29),
  (51137, 1283), (51157, 1231), (51169, 293), (51203, 29), (51241, 137),
  (51287, 29), (51307, 6637), (51329, 29), (51341, 73), (51347, 1277),
  (51361, 61), (51413, 29), (51419, 47), (51427, 29), (51439, 1811)
]

theorem elevenWitnessRows041_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows041) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
