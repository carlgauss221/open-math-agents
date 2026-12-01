import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows045 : List (ℕ × ℕ) := [
  (55109, 29), (55201, 53), (55207, 29), (55229, 73), (55291, 29),
  (55331, 53), (55343, 787), (55351, 347), (55373, 73), (55381, 433),
  (55439, 367), (55457, 137), (55661, 73), (55681, 1259), (55711, 29),
  (55763, 137), (55793, 283), (55799, 53), (55829, 1861), (55837, 29),
  (55871, 839), (55903, 53), (55921, 29), (55927, 47), (55949, 29),
  (55967, 137), (56053, 887), (56131, 29), (56171, 137), (56197, 1409),
  (56209, 103), (56237, 73), (56249, 47), (56267, 53), (56311, 103)
]

theorem elevenWitnessRows045_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows045) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
