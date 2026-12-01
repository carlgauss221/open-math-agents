import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows034 : List (ℕ × ℕ) := [
  (41953, 5449), (41957, 3877), (41981, 73), (42061, 29), (42071, 53),
  (42169, 521), (42187, 29), (42197, 73), (42239, 593), (42257, 29),
  (42281, 607), (42307, 223), (42407, 149), (42409, 53), (42437, 3691),
  (42451, 383), (42461, 53), (42463, 839), (42473, 227), (42487, 53),
  (42571, 137), (42641, 8009), (42643, 53), (42689, 521), (42701, 73),
  (42737, 73), (42743, 1997), (42793, 1231), (42797, 179), (42839, 503),
  (42853, 433), (42859, 29), (42937, 233), (42943, 29), (42953, 73)
]

theorem elevenWitnessRows034_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows034) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
