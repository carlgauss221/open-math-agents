import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows010 : List (ℕ × ℕ) := [
  (13807, 137), (13859, 653), (13883, 47), (13913, 53), (13921, 29),
  (13963, 29), (13967, 5399), (14009, 73), (14029, 61), (14033, 29),
  (14143, 2011), (14159, 29), (14173, 29), (14177, 347), (14243, 29),
  (14281, 317), (14321, 7741), (14327, 29), (14369, 29), (14389, 47),
  (14401, 233), (14407, 53), (14447, 367), (14449, 227), (14537, 29),
  (14561, 3023), (14591, 827), (14621, 29), (14683, 3533), (14713, 5449),
  (14717, 139), (14759, 137), (14779, 223), (14783, 6791), (14797, 53)
]

theorem elevenWitnessRows010_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows010) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
