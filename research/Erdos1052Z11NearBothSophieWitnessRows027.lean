import Erdos1052Z11NearSophieWitnessRows027
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows027_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows027 : List (ℕ × Bool × ℕ × ℕ) := [
  (41243, true, 7, 37), (41281, true, 157, 3457), (41387, true, 7, 37),
  (41411, true, 7, 3023), (41491, true, 271, 971), (41627, true, 7, 1153),
  (41659, true, 73, 449243), (41761, true, 23, 8641), (41771, true, 7, 7001),
  (41777, false, 97, 383), (41809, false, 577, 929), (41849, true, 23, 241),
  (41851, false, 443, 2593), (41947, true, 73, 449), (41953, false, 1153, 42307),
  (42019, false, 71, 73), (42043, false, 37, 73), (42089, false, 241, 269),
  (42139, false, 317, 262657), (42187, false, 37, 73), (42209, true, 23, 193)
]

theorem bothSophieRows027_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows027) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows027_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
