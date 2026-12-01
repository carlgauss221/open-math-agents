import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows005 : List (ℕ × ℕ) := [
  (7127, 53), (7159, 29), (7187, 29), (7213, 47), (7283, 53),
  (7309, 53), (7321, 433), (7349, 73), (7351, 47), (7369, 29),
  (7411, 29), (7451, 1231), (7487, 317), (7541, 139), (7559, 3389),
  (7583, 5807), (7603, 347), (7723, 587), (7727, 1319), (7759, 103),
  (7789, 29), (7877, 1259), (7901, 29), (7907, 53), (7949, 47),
  (7963, 103), (8053, 3517), (8089, 53), (8093, 139), (8111, 29),
  (8179, 47), (8219, 53), (8231, 137), (8237, 29), (8269, 103)
]

theorem elevenWitnessRows005_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows005) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
