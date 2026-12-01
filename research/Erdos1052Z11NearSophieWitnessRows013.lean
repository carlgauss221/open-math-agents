import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows013 : List (ℕ × Bool × ℕ) := [
  (28283, true, 7), (28289, true, 5), (28307, true, 7),
  (28387, false, 5), (28499, true, 7), (28513, false, 746497),
  (28547, false, 5), (28571, true, 7), (28579, false, 37),
  (28627, true, 73), (28643, true, 7), (28649, true, 23),
  (28657, true, 23), (28771, true, 73), (28793, false, 241),
  (28817, false, 97), (28843, true, 73), (28921, true, 23),
  (28961, false, 193), (28979, true, 7), (29027, true, 7),
  (29129, false, 241), (29147, true, 7), (29153, true, 59),
  (29179, true, 262657)
]

theorem witnessRows013_checked : witnessRows013.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
