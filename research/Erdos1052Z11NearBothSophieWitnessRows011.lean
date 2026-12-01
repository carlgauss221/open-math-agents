import Erdos1052Z11NearSophieWitnessRows011
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows011_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows011 : List (ℕ × Bool × ℕ × ℕ) := [
  (25913, false, 241, 7547), (25939, false, 443, 262657), (25969, true, 5, 577),
  (26003, true, 7, 3083), (26017, true, 23, 1153), (26083, true, 487, 34519),
  (26099, true, 7, 47), (26107, false, 59, 73), (26113, true, 8353, 101377),
  (26161, false, 577, 6011), (26203, false, 37, 73), (26209, false, 12097, 43481),
  (26267, true, 7, 37), (26297, true, 103, 241), (26387, false, 5, 7),
  (26449, true, 23, 577), (26459, true, 7, 163), (26489, false, 241, 421),
  (26539, true, 73, 27701), (26627, true, 7, 37), (26681, false, 241, 6703),
  (26801, true, 23, 97)
]

theorem bothSophieRows011_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows011) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows011_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
