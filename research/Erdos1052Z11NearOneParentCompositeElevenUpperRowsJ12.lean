import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Batteries.Tactic.OpenPrivate


namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ12

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open private parentsUpTo from Erdos1052Z11NearLastSmallParentProducts

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private def parentList (m : ℕ) : List ℕ := parentsUpTo ((10 ^ 45 - 35) / m)

private def checkParent (m p : ℕ) : Bool := coreOnlyCompositeElevenCheck (m * p - 1)

private theorem all_drop_of_slice {α : Type} {l : List α} {f : α → Bool} {i k : ℕ}
    (hFirst : ((l.drop i).take k).all f = true)
    (hRest : (l.drop (i + k)).all f = true) :
    (l.drop i).all f = true := by
  have hDrop : (l.drop i).drop k = l.drop (i + k) := List.drop_drop
  rw [← hDrop] at hRest
  rw [← List.take_append_drop k (l.drop i), List.all_append, hFirst, hRest]
  rfl

theorem parent_slice_0 :
    (((parentList 6276856753442).drop 0).take 500).all (checkParent 6276856753442) = true := by
  decide +kernel

theorem parent_slice_500 :
    (((parentList 6276856753442).drop 500).take 500).all (checkParent 6276856753442) = true := by
  decide +kernel

theorem parent_slice_1000 :
    (((parentList 6276856753442).drop 1000).take 500).all (checkParent 6276856753442) = true := by
  decide +kernel

theorem parent_slice_1500 :
    (((parentList 6276856753442).drop 1500).take 297).all (checkParent 6276856753442) = true := by
  decide +kernel

theorem multiplier_slice_1 :
    (((oneParentCompositeElevenMultipliers 12).drop 1).take 10).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem parent_tail :
    ((parentList 6276856753442).drop 1797).all (checkParent 6276856753442) = true := by
  decide +kernel

private theorem first_multiplier_checked : oneParentCompositeElevenMultiplierCheck 6276856753442 = true := by
  change ((parentList 6276856753442).drop 0).all (checkParent 6276856753442) = true
  exact all_drop_of_slice (l := (parentList 6276856753442)) (f := (checkParent 6276856753442)) (i := 0) (k := 500) parent_slice_0
    (all_drop_of_slice (l := (parentList 6276856753442)) (f := (checkParent 6276856753442)) (i := 500) (k := 500) parent_slice_500
    (all_drop_of_slice (l := (parentList 6276856753442)) (f := (checkParent 6276856753442)) (i := 1000) (k := 500) parent_slice_1000
    (all_drop_of_slice (l := (parentList 6276856753442)) (f := (checkParent 6276856753442)) (i := 1500) (k := 297) parent_slice_1500
    (parent_tail))))

private theorem first_multiplier_slice :
    (((oneParentCompositeElevenMultipliers 12).drop 0).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  have hFirst : ((oneParentCompositeElevenMultipliers 12).drop 0).take 1 = [6276856753442] := by
    decide +kernel
  simp only [hFirst, List.all_cons, List.all_nil, first_multiplier_checked, Bool.and_self]

private theorem multiplier_tail :
    ((oneParentCompositeElevenMultipliers 12).drop 11).all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem one_parent_composite_eleven_row_12 : oneParentCompositeElevenRow 12 = true := by
  change ((oneParentCompositeElevenMultipliers 12).drop 0).all oneParentCompositeElevenMultiplierCheck = true
  exact all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 12)) (f := oneParentCompositeElevenMultiplierCheck) (i := 0) (k := 1) first_multiplier_slice
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 12)) (f := oneParentCompositeElevenMultiplierCheck) (i := 1) (k := 10) multiplier_slice_1
    (multiplier_tail))

#print axioms one_parent_composite_eleven_row_12

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ12
