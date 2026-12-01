import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows013 : List (ℕ × ℕ) := [
  (17207, 137), (17209, 521), (17239, 29), (17321, 73), (17351, 29),
  (17393, 29), (17417, 233), (17443, 223), (17449, 29), (17467, 263),
  (17471, 47), (17483, 2777), (17551, 103), (17573, 73), (17579, 53),
  (17581, 137), (17681, 73), (17729, 29), (17761, 53), (17827, 29),
  (17839, 47), (17921, 137), (17939, 29), (17987, 149), (17989, 137),
  (18077, 73), (18097, 653), (18191, 29), (18229, 53), (18233, 29),
  (18257, 73), (18287, 283), (18301, 4219), (18329, 73), (18379, 307)
]

theorem elevenWitnessRows013_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows013) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
