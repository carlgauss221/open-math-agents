import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows004 : List (ℕ × ℕ) := [
  (5857, 29), (5903, 5407), (6011, 29), (6029, 367), (6067, 29),
  (6073, 149), (6133, 433), (6151, 29), (6263, 29), (6361, 29),
  (6379, 2777), (6389, 29), (6397, 233), (6451, 53), (6491, 6389),
  (6529, 29), (6551, 587), (6553, 167), (6581, 53), (6599, 29),
  (6607, 53), (6637, 103), (6691, 6491), (6709, 61), (6763, 53),
  (6803, 137), (6823, 29), (6907, 29), (6911, 347), (6917, 73),
  (6971, 53), (6983, 47), (6991, 29), (7019, 29), (7039, 4057)
]

theorem elevenWitnessRows004_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows004) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
