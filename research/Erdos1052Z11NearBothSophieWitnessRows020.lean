import Erdos1052Z11NearSophieWitnessRows020
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows020_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows020 : List (ℕ × Bool × ℕ × ℕ) := [
  (34913, false, 193, 4943), (34961, false, 97, 2161), (35027, true, 7, 367),
  (35171, true, 7, 3677), (35323, true, 73, 5119), (35339, true, 7, 37),
  (35393, true, 587, 8645761), (35491, false, 37, 73), (35507, false, 5, 7),
  (35521, true, 23, 3457), (35531, true, 7, 163), (35729, false, 97, 421),
  (35753, false, 241, 563447), (35771, true, 7, 37), (35801, true, 199, 241),
  (35923, false, 37, 73), (35969, true, 5, 769), (36011, true, 7, 1367),
  (36073, false, 1297, 117797), (36097, false, 18433, 21319), (36137, true, 23, 241)
]

theorem bothSophieRows020_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows020) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows020_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
