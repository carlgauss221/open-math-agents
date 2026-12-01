import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows020 : List (ℕ × ℕ) := [
  (25889, 47), (25919, 29), (25931, 7741), (25933, 29), (25981, 47),
  (26003, 29), (26017, 29), (26053, 149), (26113, 263), (26119, 47),
  (26161, 6491), (26227, 29), (26237, 53), (26249, 73), (26297, 29),
  (26339, 29), (26393, 53), (26423, 29), (26437, 29), (26479, 29),
  (26489, 137), (26497, 53), (26557, 137), (26627, 53), (26699, 521),
  (26701, 3923), (26711, 3947), (26759, 29), (26801, 29), (26813, 233),
  (26833, 103), (26861, 53), (26879, 227), (26921, 317), (26947, 47)
]

theorem elevenWitnessRows020_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows020) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
