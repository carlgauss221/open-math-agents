import Erdos1052Z11NearSophieWitnessRows001
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows001_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows001 : List (ℕ × Bool × ℕ × ℕ) := [
  (15289, true, 269, 433), (15299, true, 7, 709), (15331, false, 37, 73),
  (15401, false, 241, 467), (15427, false, 47, 46279), (15467, true, 7, 37),
  (15667, false, 59, 73), (15859, false, 67, 262657), (15889, true, 23, 577),
  (15937, true, 379, 3457), (16057, true, 67, 33975937), (16067, true, 7, 4931),
  (16073, true, 23, 241), (16187, true, 7, 37), (16217, true, 157, 241),
  (16267, false, 37, 73), (16363, false, 59, 487), (16369, false, 577, 5237),
  (16417, true, 23, 196993), (16451, true, 7, 59)
]

theorem bothSophieRows001_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows001) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows001_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
