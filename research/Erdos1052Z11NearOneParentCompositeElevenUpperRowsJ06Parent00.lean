import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Parent00

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open private parentsUpTo from Erdos1052Z11NearLastSmallParentProducts

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private def parentList (m : ℕ) : List ℕ := parentsUpTo ((10 ^ 45 - 35) / m)

private def checkParent (m p : ℕ) : Bool := coreOnlyCompositeElevenCheck (m * p - 1)

theorem parent_slice_0 :
    (((parentList 3543122).drop 0).take 500).all (checkParent 3543122) = true := by
  decide +kernel

#print axioms parent_slice_0

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Parent00
