import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows006 : List (ℕ × ℕ) := [
  (8293, 29), (8317, 47), (8369, 139), (8377, 29), (8387, 5087),
  (8419, 29), (8447, 29), (8461, 29), (8597, 929), (8629, 29),
  (8699, 29), (8707, 137), (8753, 73), (8779, 103), (8783, 29),
  (8821, 263), (8831, 1283), (8861, 73), (8863, 4523), (8923, 29),
  (8951, 29), (8969, 73), (9049, 29), (9059, 139), (9103, 53),
  (9127, 7621), (9133, 29), (9161, 29), (9181, 53), (9203, 29),
  (9311, 53), (9343, 29), (9391, 103), (9403, 149), (9679, 29)
]

theorem elevenWitnessRows006_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows006) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
