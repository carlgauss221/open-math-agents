import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Batteries.Tactic.OpenPrivate


namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ08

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
    (((parentList 428717762).drop 0).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_500 :
    (((parentList 428717762).drop 500).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_1000 :
    (((parentList 428717762).drop 1000).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_1500 :
    (((parentList 428717762).drop 1500).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_2000 :
    (((parentList 428717762).drop 2000).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_2500 :
    (((parentList 428717762).drop 2500).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_3000 :
    (((parentList 428717762).drop 3000).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_3500 :
    (((parentList 428717762).drop 3500).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_4000 :
    (((parentList 428717762).drop 4000).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_4500 :
    (((parentList 428717762).drop 4500).take 500).all (checkParent 428717762) = true := by
  decide +kernel

theorem parent_slice_5000 :
    (((parentList 428717762).drop 5000).take 285).all (checkParent 428717762) = true := by
  decide +kernel

theorem multiplier_slice_1 :
    (((oneParentCompositeElevenMultipliers 8).drop 1).take 8).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_9 :
    (((oneParentCompositeElevenMultipliers 8).drop 9).take 2).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_11 :
    (((oneParentCompositeElevenMultipliers 8).drop 11).take 2).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_13 :
    (((oneParentCompositeElevenMultipliers 8).drop 13).take 3).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem parent_tail :
    ((parentList 428717762).drop 5285).all (checkParent 428717762) = true := by
  decide +kernel

private theorem first_multiplier_checked : oneParentCompositeElevenMultiplierCheck 428717762 = true := by
  change ((parentList 428717762).drop 0).all (checkParent 428717762) = true
  exact all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 0) (k := 500) parent_slice_0
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 500) (k := 500) parent_slice_500
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 1000) (k := 500) parent_slice_1000
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 1500) (k := 500) parent_slice_1500
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 2000) (k := 500) parent_slice_2000
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 2500) (k := 500) parent_slice_2500
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 3000) (k := 500) parent_slice_3000
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 3500) (k := 500) parent_slice_3500
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 4000) (k := 500) parent_slice_4000
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 4500) (k := 500) parent_slice_4500
    (all_drop_of_slice (l := (parentList 428717762)) (f := (checkParent 428717762)) (i := 5000) (k := 285) parent_slice_5000
    (parent_tail)))))))))))

private theorem first_multiplier_slice :
    (((oneParentCompositeElevenMultipliers 8).drop 0).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  have hFirst : ((oneParentCompositeElevenMultipliers 8).drop 0).take 1 = [428717762] := by
    decide +kernel
  simp only [hFirst, List.all_cons, List.all_nil, first_multiplier_checked, Bool.and_self]

private theorem multiplier_tail :
    ((oneParentCompositeElevenMultipliers 8).drop 16).all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem one_parent_composite_eleven_row_8 : oneParentCompositeElevenRow 8 = true := by
  change ((oneParentCompositeElevenMultipliers 8).drop 0).all oneParentCompositeElevenMultiplierCheck = true
  exact all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 8)) (f := oneParentCompositeElevenMultiplierCheck) (i := 0) (k := 1) first_multiplier_slice
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 8)) (f := oneParentCompositeElevenMultiplierCheck) (i := 1) (k := 8) multiplier_slice_1
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 8)) (f := oneParentCompositeElevenMultiplierCheck) (i := 9) (k := 2) multiplier_slice_9
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 8)) (f := oneParentCompositeElevenMultiplierCheck) (i := 11) (k := 2) multiplier_slice_11
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 8)) (f := oneParentCompositeElevenMultiplierCheck) (i := 13) (k := 3) multiplier_slice_13
    (multiplier_tail)))))

#print axioms one_parent_composite_eleven_row_8

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ08
