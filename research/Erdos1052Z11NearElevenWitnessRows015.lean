import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows015 : List (ℕ × ℕ) := [
  (19661, 29), (19681, 7993), (19717, 29), (19727, 653), (19759, 29),
  (19763, 53), (19801, 29), (19843, 29), (19927, 29), (19949, 73),
  (20011, 29), (20023, 53), (20047, 47), (20063, 137), (20113, 6619),
  (20123, 29), (20129, 61), (20219, 619), (20231, 47), (20249, 29),
  (20297, 3691), (20333, 29), (20347, 29), (20407, 103), (20431, 29),
  (20599, 29), (20639, 3877), (20719, 521), (20743, 137), (20753, 29),
  (20809, 29), (20849, 73), (20903, 179), (20921, 29), (20947, 137)
]

theorem elevenWitnessRows015_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows015) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
