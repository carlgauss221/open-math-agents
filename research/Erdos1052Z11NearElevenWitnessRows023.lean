import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows023 : List (ℕ × ℕ) := [
  (29383, 53), (29429, 521), (29453, 73), (29483, 139), (29573, 29),
  (29671, 29), (29683, 479), (29741, 29), (29759, 139), (29819, 367),
  (29833, 653), (29851, 53), (29867, 29), (29881, 29), (29917, 5701),
  (29921, 73), (29983, 47), (30029, 47), (30091, 29), (30133, 29),
  (30137, 53), (30197, 149), (30203, 29), (30241, 53), (30259, 29),
  (30271, 149), (30293, 53), (30313, 307), (30319, 53), (30347, 1733),
  (30389, 73), (30403, 103), (30467, 137), (30493, 149), (30497, 29)
]

theorem elevenWitnessRows023_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows023) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
