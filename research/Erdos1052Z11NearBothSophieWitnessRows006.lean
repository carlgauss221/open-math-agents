import Erdos1052Z11NearSophieWitnessRows006
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows006_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows006 : List (ℕ × Bool × ℕ × ℕ) := [
  (19867, false, 37, 73), (19891, true, 271, 619279), (19937, true, 23, 193),
  (19961, true, 157, 241), (20051, true, 7, 881), (20089, true, 5, 26232337),
  (20113, true, 23, 577), (20129, false, 193, 32059), (20147, true, 7, 37),
  (20353, true, 7309, 17047297), (20393, false, 241, 599), (20483, true, 7, 42727),
  (20521, true, 421, 1297), (20611, false, 67, 271), (20747, false, 5, 7),
  (20753, false, 97, 199), (20809, true, 67, 33975937), (20849, false, 97, 223),
  (20857, false, 433, 2357), (20873, false, 241, 797), (20939, true, 7, 37)
]

theorem bothSophieRows006_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows006) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows006_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
