import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows017 : List (ℕ × ℕ) := [
  (22073, 73), (22111, 29), (22129, 53), (22133, 227), (22259, 53),
  (22283, 607), (22307, 29), (22433, 29), (22447, 29), (22501, 149),
  (22613, 73), (22643, 29), (22691, 61), (22699, 29), (22727, 29),
  (22741, 29), (22769, 29), (22777, 659), (22783, 29), (22853, 29),
  (22861, 179), (22901, 73), (22963, 4229), (22993, 29), (23063, 29),
  (23117, 53), (23167, 149), (23197, 433), (23203, 29), (23279, 1861),
  (23291, 859), (23327, 137), (23447, 2939), (23497, 29), (23531, 137)
]

theorem elevenWitnessRows017_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows017) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
