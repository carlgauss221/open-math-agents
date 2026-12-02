import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Batteries.Tactic.OpenPrivate


namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open private parentsUpTo from Erdos1052Z11NearLastSmallParentProducts

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private def parentList (m : ℕ) : List ℕ := parentsUpTo ((10 ^ 45 - 35) / m)

private def checkParent (m p : ℕ) : Bool := coreOnlyCompositeElevenCheck (m * p - 1)

theorem parent_slice_2500 :
    (((parentList 3543122).drop 2500).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_3000 :
    (((parentList 3543122).drop 3000).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_3500 :
    (((parentList 3543122).drop 3500).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_4000 :
    (((parentList 3543122).drop 4000).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_4500 :
    (((parentList 3543122).drop 4500).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_5000 :
    (((parentList 3543122).drop 5000).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_5500 :
    (((parentList 3543122).drop 5500).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_6000 :
    (((parentList 3543122).drop 6000).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_6500 :
    (((parentList 3543122).drop 6500).take 500).all (checkParent 3543122) = true := by
  decide +kernel

theorem parent_slice_7000 :
    (((parentList 3543122).drop 7000).take 152).all (checkParent 3543122) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06
