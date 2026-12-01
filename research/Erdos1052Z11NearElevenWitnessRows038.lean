import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows038 : List (ℕ × ℕ) := [
  (46499, 29), (46523, 607), (46559, 167), (46589, 47), (46643, 293),
  (46727, 47), (46751, 29), (46829, 53), (46877, 29), (46919, 29),
  (46957, 47), (47017, 29), (47059, 29), (47093, 73), (47111, 653),
  (47129, 29), (47143, 29), (47161, 137), (47221, 1231), (47297, 29),
  (47381, 29), (47417, 47), (47491, 839), (47501, 137), (47513, 149),
  (47563, 29), (47653, 7993), (47699, 139), (47701, 61), (47713, 53),
  (47741, 73), (47743, 103), (47807, 137), (47819, 1811), (47857, 29)
]

theorem elevenWitnessRows038_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows038) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
