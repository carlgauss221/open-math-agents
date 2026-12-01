import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows007 : List (ℕ × ℕ) := [
  (9697, 47), (9721, 29), (9781, 839), (9791, 29), (9829, 137),
  (9833, 29), (9857, 53), (9901, 103), (9929, 227), (9931, 29),
  (10039, 53), (10067, 137), (10093, 1163), (10141, 29), (10163, 139),
  (10223, 179), (10247, 53), (10267, 29), (10271, 137), (10273, 53),
  (10331, 317), (10391, 283), (10477, 29), (10559, 53), (10589, 29),
  (10651, 739), (10711, 503), (10781, 137), (10883, 29), (10949, 53),
  (10957, 149), (11027, 53), (11093, 29), (11131, 53), (11213, 503)
]

theorem elevenWitnessRows007_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows007) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
