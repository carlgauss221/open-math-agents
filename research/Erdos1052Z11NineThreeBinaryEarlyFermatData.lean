import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart00
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart01
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart02
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart03
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart04
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart05
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart06
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart07
import Erdos1052Z11NineThreeBinaryCandidateData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

open OMA.Erdos1052Z11NineThreeBinaryCandidateData (remainingThreeBinaryIndices)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck sophieNormalizedBlock)
open private remainingThreeBinaryIndexList remaining_indices_nodup
  from Erdos1052Z11NineThreeBinaryCandidateData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem checkedThrough1 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00) (right := earlyFermatRowsPart01)
    earlyFermatRowsPart00_checked earlyFermatRowsPart01_checked

private theorem checkedThrough2 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00 ++ earlyFermatRowsPart01) (right := earlyFermatRowsPart02)
    checkedThrough1 earlyFermatRowsPart02_checked

private theorem checkedThrough3 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02) (right := earlyFermatRowsPart03)
    checkedThrough2 earlyFermatRowsPart03_checked

private theorem checkedThrough4 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03) (right := earlyFermatRowsPart04)
    checkedThrough3 earlyFermatRowsPart04_checked

private theorem checkedThrough5 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04 ++ earlyFermatRowsPart05).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04) (right := earlyFermatRowsPart05)
    checkedThrough4 earlyFermatRowsPart05_checked

private theorem checkedThrough6 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04 ++ earlyFermatRowsPart05 ++ earlyFermatRowsPart06).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04 ++ earlyFermatRowsPart05) (right := earlyFermatRowsPart06)
    checkedThrough5 earlyFermatRowsPart06_checked

private theorem checkedThrough7 : (earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04 ++ earlyFermatRowsPart05 ++ earlyFermatRowsPart06 ++ earlyFermatRowsPart07).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++ earlyFermatRowsPart04 ++ earlyFermatRowsPart05 ++ earlyFermatRowsPart06) (right := earlyFermatRowsPart07)
    checkedThrough6 earlyFermatRowsPart07_checked

private def earlyFermatRows : List (ℕ × Bool × ℕ) :=
  earlyFermatRowsPart00 ++ earlyFermatRowsPart01 ++ earlyFermatRowsPart02 ++ earlyFermatRowsPart03 ++
    earlyFermatRowsPart04 ++ earlyFermatRowsPart05 ++ earlyFermatRowsPart06 ++ earlyFermatRowsPart07

private theorem early_fermat_rows_checked : earlyFermatRows.all earlyFermatRowCheck = true :=
  checkedThrough7

private theorem checked_prefix_matches :
    ((remainingThreeBinaryIndexList.filter (fun s => decide (s < 27017))) ==
      earlyFermatRows.map Prod.fst) = true := by
  decide +kernel

/-- A catalog index below 27017 has a checked Fermat witness and a divisor
excluding the other sign. -/
theorem early_fermat_witness_of_index {s : ℕ}
    (hIndex : s ∈ remainingThreeBinaryIndices) (hCut : s < 27017) :
    ∃ sign r, sophieSuccessorRowCheck s (!sign) r = true ∧
      ¬ (sophieNormalizedBlock s sign).Prime := by
  have hFiltered : s ∈ remainingThreeBinaryIndexList.filter (fun s => decide (s < 27017)) :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hIndex,decide_eq_true hCut⟩
  have hMatches := eq_of_beq checked_prefix_matches
  rw [hMatches] at hFiltered
  obtain ⟨⟨t,sign,r⟩,hRow,hEq⟩ := List.mem_map.mp hFiltered
  change t = s at hEq
  subst t
  have hChecked := List.all_eq_true.mp early_fermat_rows_checked (s,sign,r) hRow
  exact ⟨sign,r,early_fermat_row_sound hChecked⟩

/-- The upper part remaining after the first 64 Fermat exclusions. -/
def upperThreeBinaryIndices : Finset ℕ :=
  remainingThreeBinaryIndices.filter (fun s => 27017 ≤ s)

private theorem filter_toFinset_eq (indices : List ℕ) :
    indices.toFinset.filter (fun s => 27017 ≤ s) =
      (indices.filter (fun s => decide (27017 ≤ s))).toFinset := by
  ext s
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]

private theorem upper_list_length :
    (remainingThreeBinaryIndexList.filter (fun s => decide (27017 ≤ s))).length = 224 := by
  decide +kernel

theorem upper_three_binary_indices_card : upperThreeBinaryIndices.card = 224 :=
  (congrArg Finset.card (filter_toFinset_eq remainingThreeBinaryIndexList)).trans
    ((List.toFinset_card_of_nodup (remaining_indices_nodup.filter _)).trans upper_list_length)

#print axioms early_fermat_witness_of_index
#print axioms upper_three_binary_indices_card

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
