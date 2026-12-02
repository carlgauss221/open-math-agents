import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Batteries.Tactic.OpenPrivate

import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Parent00
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Page01
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Page02
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Page03
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Page04

import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06ParentsRemaining

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06Parent00 (parent_slice_0)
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

theorem multiplier_slice_1 :
    (((oneParentCompositeElevenMultipliers 6).drop 1).take 7).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_8 :
    (((oneParentCompositeElevenMultipliers 6).drop 8).take 2).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_10 :
    (((oneParentCompositeElevenMultipliers 6).drop 10).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_11 :
    (((oneParentCompositeElevenMultipliers 6).drop 11).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_12 :
    (((oneParentCompositeElevenMultipliers 6).drop 12).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_13 :
    (((oneParentCompositeElevenMultipliers 6).drop 13).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_14 :
    (((oneParentCompositeElevenMultipliers 6).drop 14).take 7).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_21 :
    (((oneParentCompositeElevenMultipliers 6).drop 21).take 5).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem multiplier_slice_26 :
    (((oneParentCompositeElevenMultipliers 6).drop 26).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

private theorem parent_tail :
    ((parentList 3543122).drop 7152).all (checkParent 3543122) = true := by
  decide +kernel

private theorem first_multiplier_checked : oneParentCompositeElevenMultiplierCheck 3543122 = true := by
  change ((parentList 3543122).drop 0).all (checkParent 3543122) = true
  exact all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 0) (k := 500) parent_slice_0
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 500) (k := 500) parent_slice_500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 1000) (k := 500) parent_slice_1000
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 1500) (k := 500) parent_slice_1500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 2000) (k := 500) parent_slice_2000
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 2500) (k := 500) parent_slice_2500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 3000) (k := 500) parent_slice_3000
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 3500) (k := 500) parent_slice_3500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 4000) (k := 500) parent_slice_4000
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 4500) (k := 500) parent_slice_4500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 5000) (k := 500) parent_slice_5000
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 5500) (k := 500) parent_slice_5500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 6000) (k := 500) parent_slice_6000
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 6500) (k := 500) parent_slice_6500
    (all_drop_of_slice (l := (parentList 3543122)) (f := (checkParent 3543122)) (i := 7000) (k := 152) parent_slice_7000
    (parent_tail)))))))))))))))

private theorem first_multiplier_slice :
    (((oneParentCompositeElevenMultipliers 6).drop 0).take 1).all
      oneParentCompositeElevenMultiplierCheck = true := by
  have hFirst : ((oneParentCompositeElevenMultipliers 6).drop 0).take 1 = [3543122] := by
    decide +kernel
  simp only [hFirst, List.all_cons, List.all_nil, first_multiplier_checked, Bool.and_self]

private theorem multiplier_tail :
    ((oneParentCompositeElevenMultipliers 6).drop 27).all oneParentCompositeElevenMultiplierCheck = true := by
  decide +kernel

theorem one_parent_composite_eleven_row_6 : oneParentCompositeElevenRow 6 = true := by
  change ((oneParentCompositeElevenMultipliers 6).drop 0).all oneParentCompositeElevenMultiplierCheck = true
  exact all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 0) (k := 1) first_multiplier_slice
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 1) (k := 7) multiplier_slice_1
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 8) (k := 2) multiplier_slice_8
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 10) (k := 1) multiplier_slice_10
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 11) (k := 1) multiplier_slice_11
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 12) (k := 1) multiplier_slice_12
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 13) (k := 1) multiplier_slice_13
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 14) (k := 7) multiplier_slice_14
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 21) (k := 5) multiplier_slice_21
    (all_drop_of_slice (l := (oneParentCompositeElevenMultipliers 6)) (f := oneParentCompositeElevenMultiplierCheck) (i := 26) (k := 1) multiplier_slice_26
    (multiplier_tail))))))))))

#print axioms one_parent_composite_eleven_row_6

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06
