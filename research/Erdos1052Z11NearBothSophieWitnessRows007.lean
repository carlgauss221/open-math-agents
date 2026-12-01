import Erdos1052Z11NearSophieWitnessRows007
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows007_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows007 : List (ℕ × Bool × ℕ × ℕ) := [
  (20947, false, 37, 73), (21017, false, 241, 1049), (21019, false, 37, 73),
  (21067, false, 5, 73), (21107, true, 7, 29921), (21121, true, 971, 329473),
  (21179, true, 7, 3463), (21193, false, 433, 35839), (21227, true, 7, 37),
  (21323, true, 7, 59), (21419, true, 7, 227569), (21481, false, 433, 1523),
  (21563, true, 7, 9940837), (21611, true, 7, 7451), (21617, true, 23, 97),
  (21649, false, 577, 4651), (21683, true, 7, 47), (21739, false, 37, 73),
  (21881, true, 23, 241)
]

theorem bothSophieRows007_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows007) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows007_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
