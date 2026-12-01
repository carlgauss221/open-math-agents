import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows025 : List (ℕ × ℕ) := [
  (31883, 29), (31907, 1283), (31957, 53), (31963, 61), (32009, 29),
  (32029, 521), (32057, 2777), (32099, 47), (32117, 73), (32159, 521),
  (32191, 29), (32233, 29), (32297, 73), (32303, 29), (32321, 53),
  (32341, 103), (32359, 29), (32371, 137), (32381, 139), (32441, 73),
  (32443, 29), (32467, 47), (32497, 233), (32503, 53), (32579, 619),
  (32609, 137), (32633, 53), (32713, 149), (32779, 29), (32801, 73),
  (32909, 73), (32933, 29), (32957, 929), (33037, 1259), (33073, 29)
]

theorem elevenWitnessRows025_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows025) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
