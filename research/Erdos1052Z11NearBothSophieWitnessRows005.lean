import Erdos1052Z11NearSophieWitnessRows005
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows005_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows005 : List (ℕ × Bool × ℕ × ℕ) := [
  (18521, true, 163, 241), (18587, true, 7, 191), (18593, false, 193, 4987),
  (18691, true, 73, 28571), (18713, true, 23, 241), (18947, false, 5, 7),
  (18979, true, 73, 35149), (19009, true, 2693, 331777), (19051, true, 73, 6926797),
  (19073, true, 223, 769), (19211, true, 7, 37), (19249, true, 5, 577),
  (19259, true, 7, 797), (19403, true, 7, 191), (19457, true, 463, 14241793),
  (19507, false, 37, 73), (19571, true, 7, 37), (19577, false, 241, 269),
  (19739, true, 7, 509), (19753, true, 67, 433), (19763, true, 7, 971),
  (19777, false, 3457, 11159), (19793, false, 97, 311), (19819, false, 67, 2593)
]

theorem bothSophieRows005_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows005) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows005_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
