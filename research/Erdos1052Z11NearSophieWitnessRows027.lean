import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows027 : List (ℕ × Bool × ℕ) := [
  (41243, true, 7), (41281, true, 157), (41299, true, 73),
  (41387, true, 7), (41411, true, 7), (41491, true, 271),
  (41513, false, 241), (41627, true, 7), (41659, true, 73),
  (41761, true, 23), (41771, true, 7), (41777, false, 97),
  (41809, false, 577), (41849, true, 23), (41851, false, 443),
  (41947, true, 73), (41953, false, 1153), (42019, false, 71),
  (42043, false, 37), (42089, false, 241), (42131, true, 7),
  (42139, false, 317), (42187, false, 37), (42209, true, 23),
  (42257, false, 97)
]

theorem witnessRows027_checked : witnessRows027.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
