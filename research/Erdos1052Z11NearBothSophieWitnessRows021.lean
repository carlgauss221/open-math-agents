import Erdos1052Z11NearSophieWitnessRows021
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows021_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows021 : List (ℕ × Bool × ℕ × ℕ) := [
  (36217, true, 23, 33975937), (36241, true, 223, 577), (36307, false, 5, 262657),
  (36451, false, 67, 21871), (36497, false, 97, 103), (36563, true, 7, 37),
  (36587, true, 7, 47), (36691, true, 73, 169843), (36793, true, 797, 2081377),
  (36809, true, 59, 241), (36857, false, 241, 906541), (36899, true, 7, 2415689),
  (36913, true, 67, 577), (36931, false, 37, 73), (36979, false, 67, 73),
  (37049, true, 5, 241), (37097, true, 23, 241), (37123, true, 73, 64969),
  (37217, false, 193, 3547), (37243, false, 59, 262657), (37273, true, 23, 433),
  (37307, false, 5, 7)
]

theorem bothSophieRows021_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows021) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows021_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
