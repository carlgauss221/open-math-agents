import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows000 : List (ℕ × ℕ) := [
  (193, 433), (419, 53), (449, 149), (503, 139), (569, 521),
  (607, 29), (641, 139), (823, 103), (827, 1997), (829, 233),
  (863, 6899), (977, 73), (1061, 233), (1097, 29), (1181, 29),
  (1223, 29), (1229, 73), (1279, 29), (1447, 29), (1459, 53),
  (1471, 653), (1499, 137), (1511, 53), (1559, 29), (1583, 1277),
  (1597, 433), (1601, 29), (1607, 139), (1669, 137), (1699, 29),
  (1733, 73), (1747, 263), (1867, 29), (1873, 137), (1889, 1861)
]

theorem elevenWitnessRows000_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows000) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
