import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows010 : List (ℕ × Bool × ℕ) := [
  (24659, true, 7), (24697, true, 23), (24809, false, 241),
  (24889, true, 59), (24907, false, 37), (24971, true, 7),
  (24977, true, 59), (25033, true, 67), (25057, true, 157),
  (25097, false, 241), (25121, true, 59), (25163, true, 7),
  (25219, false, 71), (25243, true, 73), (25307, true, 7),
  (25339, false, 37), (25577, true, 23), (25603, true, 73),
  (25657, true, 23), (25667, false, 5), (25747, false, 5),
  (25763, true, 7), (25793, false, 129793), (25801, false, 433),
  (25841, true, 23)
]

theorem witnessRows010_checked : witnessRows010.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
