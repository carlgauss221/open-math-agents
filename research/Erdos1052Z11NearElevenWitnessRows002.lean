import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows002 : List (ℕ × ℕ) := [
  (3181, 503), (3191, 487), (3221, 317), (3253, 29), (3331, 53),
  (3373, 103), (3433, 433), (3449, 29), (3461, 53), (3463, 29),
  (3557, 149), (3593, 4159), (3659, 29), (3671, 47), (3673, 29),
  (3761, 1231), (3779, 149), (3833, 367), (3947, 47), (4079, 29),
  (4093, 29), (4111, 53), (4129, 859), (4157, 293), (4177, 29),
  (4217, 73), (4219, 29), (4229, 139), (4253, 73), (4289, 29),
  (4327, 317), (4339, 521), (4391, 61), (4421, 929), (4519, 149)
]

theorem elevenWitnessRows002_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows002) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
