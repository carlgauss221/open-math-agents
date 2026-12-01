import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows036 : List (ℕ × ℕ) := [
  (44189, 29), (44273, 29), (44351, 1231), (44381, 47), (44417, 1663),
  (44507, 227), (44519, 47), (44617, 317), (44623, 29), (44683, 103),
  (44701, 149), (44797, 433), (44819, 29), (44879, 53), (44893, 5231),
  (44909, 233), (44917, 29), (44939, 139), (44959, 29), (44971, 223),
  (45007, 1231), (45013, 433), (45061, 53), (45127, 29), (45139, 53),
  (45161, 3347), (45191, 53), (45289, 179), (45293, 73), (45341, 3079),
  (45427, 137), (45439, 47), (45533, 29), (45557, 367), (45589, 29)
]

theorem elevenWitnessRows036_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows036) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
