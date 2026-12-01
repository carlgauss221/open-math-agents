import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows021 : List (ℕ × ℕ) := [
  (26981, 827), (27017, 53), (27059, 1823), (27067, 29), (27143, 593),
  (27191, 4229), (27253, 307), (27271, 137), (27277, 29), (27361, 29),
  (27431, 29), (27437, 73), (27449, 61), (27479, 521), (27509, 73),
  (27551, 139), (27581, 73), (27617, 73), (27631, 1019), (27653, 73),
  (27673, 1567), (27749, 1733), (27751, 103), (27779, 503), (27851, 29),
  (27883, 137), (27893, 29), (27901, 53), (27953, 53), (28031, 53),
  (28181, 61), (28229, 29), (28279, 1231), (28393, 137), (28433, 3733)
]

theorem elevenWitnessRows021_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows021) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
