import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows021 : List (ℕ × Bool × ℕ) := [
  (36217, true, 23), (36241, true, 223), (36299, true, 7),
  (36307, false, 5), (36353, true, 5801), (36451, false, 67),
  (36497, false, 97), (36563, true, 7), (36587, true, 7),
  (36691, true, 73), (36697, false, 433), (36793, true, 797),
  (36809, true, 59), (36857, false, 241), (36899, true, 7),
  (36913, true, 67), (36931, false, 37), (36979, false, 67),
  (37049, true, 5), (37097, true, 23), (37123, true, 73),
  (37217, false, 193), (37243, false, 59), (37273, true, 23),
  (37307, false, 5)
]

theorem witnessRows021_checked : witnessRows021.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
