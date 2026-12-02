import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Batteries.Tactic.OpenPrivate


namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ14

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
    (((parentList 759499667166482).drop 0).take 500).all (checkParent 759499667166482) = true := by
  decide +kernel

theorem parent_slice_500 :
    (((parentList 759499667166482).drop 500).take 495).all (checkParent 759499667166482) = true := by
  decide +kernel

theorem multiplier_slice_1 :
    (((oneParentCompositeElevenMultipliers 14).drop 1).take 7).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem parent_tail :
    ((parentList 759499667166482).drop 995).all (checkParent 759499667166482) = true := by
  decide +kernel

private theorem first_multiplier_checked : oneParentCompositeElevenMultiplierCheck 759499667166482 = true := by
  change ((parentList 759499667166482).drop 0).all (checkParent 759499667166482) = true
  exact all_drop_of_slice (l := (parentList 759499667166482)) (f := (checkParent 759499667166482)) (i := 0) (k := 500) parent_slice_0
    (all_drop_of_slice (l := (parentList 759499667166482)) (f := (checkParent 759499667166482)) (i := 500) (k := 495) parent_slice_500
    (parent_tail))

private theorem first_multiplier_slice :
    (((oneParentCompositeElevenMultipliers 14).drop 0).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  have hFirst : ((oneParentCompositeElevenMultipliers 14).drop 0).take 1 = [759499667166482] := by
    decide +kernel
  simp only [hFirst, List.all_cons, List.all_nil, first_multiplier_checked, Bool.and_self]

private theorem multiplier_tail :
    ((oneParentCompositeElevenMultipliers 14).drop 8).all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem one_parent_composite_eleven_row_14 : oneParentCompositeElevenRow 14 = true := by
  change ((oneParentCompositeElevenMultipliers 14).drop 0).all oneParentCompositeElevenMultiplierCheck = true
  exact all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 14)) (f := oneParentCompositeElevenMultiplierCheck) (i := 0) (k := 1) first_multiplier_slice
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 14)) (f := oneParentCompositeElevenMultiplierCheck) (i := 1) (k := 7) multiplier_slice_1
    (multiplier_tail))

#print axioms one_parent_composite_eleven_row_14

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ14
