import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows035 : List (ℕ × ℕ) := [
  (42961, 433), (42979, 137), (42989, 73), (43013, 29), (43093, 47),
  (43189, 53), (43237, 29), (43271, 6491), (43283, 139), (43331, 179),
  (43391, 29), (43397, 53), (43411, 4349), (43457, 73), (43499, 2699),
  (43543, 4057), (43573, 29), (43579, 53), (43609, 433), (43649, 887),
  (43669, 317), (43717, 433), (43777, 307), (43783, 29), (43787, 53),
  (43853, 29), (43889, 73), (43891, 53), (43933, 347), (43951, 29),
  (43997, 73), (44041, 61), (44101, 137), (44111, 139), (44119, 29)
]

theorem elevenWitnessRows035_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows035) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
