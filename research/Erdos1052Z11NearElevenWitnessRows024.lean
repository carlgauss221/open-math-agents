import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows024 : List (ℕ × ℕ) := [
  (30593, 4099), (30631, 53), (30661, 2683), (30671, 137), (30703, 1823),
  (30713, 73), (30727, 859), (30757, 233), (30841, 137), (30853, 1409),
  (30859, 521), (30869, 929), (30937, 149), (31079, 137), (31139, 139),
  (31147, 137), (31177, 53), (31181, 73), (31183, 29), (31189, 433),
  (31307, 53), (31321, 103), (31333, 53), (31379, 29), (31477, 29),
  (31513, 433), (31541, 53), (31543, 3733), (31547, 29), (31567, 53),
  (31583, 179), (31627, 103), (31687, 29), (31723, 53), (31727, 809)
]

theorem elevenWitnessRows024_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows024) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
