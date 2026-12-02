import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart00
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart01
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart02
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart03
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart04
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart05
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart06
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart07
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart08
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart09
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart10
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart11
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart12
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart13
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart14
import Erdos1052Z11NineThreeBinaryMiddleFermatDataPart15
import Erdos1052Z11NineThreeBinaryEarlyFermatData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryMiddleFermatRows

open OMA.Erdos1052Z11NineThreeBinaryCandidateData (remainingThreeBinaryIndices)
open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
  (earlyFermatRowCheck early_fermat_row_sound early_fermat_checked_append upperThreeBinaryIndices)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck sophieNormalizedBlock)
open private remainingThreeBinaryIndexList remaining_indices_nodup
  from Erdos1052Z11NineThreeBinaryCandidateData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def rowsLevel1Group0 : List (ℕ × Bool × ℕ) := middleFermatRowsPart00 ++ middleFermatRowsPart01

private theorem rowsLevel1Group0_checked : rowsLevel1Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart00) (right := middleFermatRowsPart01)
    middleFermatRowsPart00_checked middleFermatRowsPart01_checked

private def rowsLevel1Group1 : List (ℕ × Bool × ℕ) := middleFermatRowsPart02 ++ middleFermatRowsPart03

private theorem rowsLevel1Group1_checked : rowsLevel1Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart02) (right := middleFermatRowsPart03)
    middleFermatRowsPart02_checked middleFermatRowsPart03_checked

private def rowsLevel1Group2 : List (ℕ × Bool × ℕ) := middleFermatRowsPart04 ++ middleFermatRowsPart05

private theorem rowsLevel1Group2_checked : rowsLevel1Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart04) (right := middleFermatRowsPart05)
    middleFermatRowsPart04_checked middleFermatRowsPart05_checked

private def rowsLevel1Group3 : List (ℕ × Bool × ℕ) := middleFermatRowsPart06 ++ middleFermatRowsPart07

private theorem rowsLevel1Group3_checked : rowsLevel1Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart06) (right := middleFermatRowsPart07)
    middleFermatRowsPart06_checked middleFermatRowsPart07_checked

private def rowsLevel1Group4 : List (ℕ × Bool × ℕ) := middleFermatRowsPart08 ++ middleFermatRowsPart09

private theorem rowsLevel1Group4_checked : rowsLevel1Group4.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart08) (right := middleFermatRowsPart09)
    middleFermatRowsPart08_checked middleFermatRowsPart09_checked

private def rowsLevel1Group5 : List (ℕ × Bool × ℕ) := middleFermatRowsPart10 ++ middleFermatRowsPart11

private theorem rowsLevel1Group5_checked : rowsLevel1Group5.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart10) (right := middleFermatRowsPart11)
    middleFermatRowsPart10_checked middleFermatRowsPart11_checked

private def rowsLevel1Group6 : List (ℕ × Bool × ℕ) := middleFermatRowsPart12 ++ middleFermatRowsPart13

private theorem rowsLevel1Group6_checked : rowsLevel1Group6.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart12) (right := middleFermatRowsPart13)
    middleFermatRowsPart12_checked middleFermatRowsPart13_checked

private def rowsLevel1Group7 : List (ℕ × Bool × ℕ) := middleFermatRowsPart14 ++ middleFermatRowsPart15

private theorem rowsLevel1Group7_checked : rowsLevel1Group7.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := middleFermatRowsPart14) (right := middleFermatRowsPart15)
    middleFermatRowsPart14_checked middleFermatRowsPart15_checked

private def rowsLevel2Group0 : List (ℕ × Bool × ℕ) := rowsLevel1Group0 ++ rowsLevel1Group1

private theorem rowsLevel2Group0_checked : rowsLevel2Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel1Group0) (right := rowsLevel1Group1)
    rowsLevel1Group0_checked rowsLevel1Group1_checked

private def rowsLevel2Group1 : List (ℕ × Bool × ℕ) := rowsLevel1Group2 ++ rowsLevel1Group3

private theorem rowsLevel2Group1_checked : rowsLevel2Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel1Group2) (right := rowsLevel1Group3)
    rowsLevel1Group2_checked rowsLevel1Group3_checked

private def rowsLevel2Group2 : List (ℕ × Bool × ℕ) := rowsLevel1Group4 ++ rowsLevel1Group5

private theorem rowsLevel2Group2_checked : rowsLevel2Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel1Group4) (right := rowsLevel1Group5)
    rowsLevel1Group4_checked rowsLevel1Group5_checked

private def rowsLevel2Group3 : List (ℕ × Bool × ℕ) := rowsLevel1Group6 ++ rowsLevel1Group7

private theorem rowsLevel2Group3_checked : rowsLevel2Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel1Group6) (right := rowsLevel1Group7)
    rowsLevel1Group6_checked rowsLevel1Group7_checked

private def rowsLevel3Group0 : List (ℕ × Bool × ℕ) := rowsLevel2Group0 ++ rowsLevel2Group1

private theorem rowsLevel3Group0_checked : rowsLevel3Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel2Group0) (right := rowsLevel2Group1)
    rowsLevel2Group0_checked rowsLevel2Group1_checked

private def rowsLevel3Group1 : List (ℕ × Bool × ℕ) := rowsLevel2Group2 ++ rowsLevel2Group3

private theorem rowsLevel3Group1_checked : rowsLevel3Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel2Group2) (right := rowsLevel2Group3)
    rowsLevel2Group2_checked rowsLevel2Group3_checked

private def rowsLevel4Group0 : List (ℕ × Bool × ℕ) := rowsLevel3Group0 ++ rowsLevel3Group1

private theorem rowsLevel4Group0_checked : rowsLevel4Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rowsLevel3Group0) (right := rowsLevel3Group1)
    rowsLevel3Group0_checked rowsLevel3Group1_checked

private theorem checked_middle_matches :
    ((remainingThreeBinaryIndexList.filter (fun s => decide (27017 ≤ s ∧ s < 50833))) ==
      rowsLevel4Group0.map Prod.fst) = true := by
  decide +kernel

/-- The entire interval of the current catalog below 50833 has a signed Fermat certificate. -/
theorem middle_fermat_witness_of_index {s : ℕ}
    (hIndex : s ∈ upperThreeBinaryIndices) (hCut : s < 50833) :
    ∃ sign r, sophieSuccessorRowCheck s (!sign) r = true ∧
      ¬ (sophieNormalizedBlock s sign).Prime := by
  obtain ⟨hListed,hLower⟩ := Finset.mem_filter.mp hIndex
  have hMiddle : s ∈ remainingThreeBinaryIndexList.filter (fun s => decide (27017 ≤ s ∧ s < 50833)) :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hListed, decide_eq_true ⟨hLower,hCut⟩⟩
  have hMatches := eq_of_beq checked_middle_matches
  rw [hMatches] at hMiddle
  obtain ⟨⟨t,sign,r⟩,hRow,hEq⟩ := List.mem_map.mp hMiddle
  change t = s at hEq
  subst t
  have hChecked := List.all_eq_true.mp rowsLevel4Group0_checked (s,sign,r) hRow
  exact ⟨sign,r,early_fermat_row_sound hChecked⟩

/-- The remaining part of the catalog above the checked Fermat interval. -/
def higherThreeBinaryIndices : Finset ℕ :=
  remainingThreeBinaryIndices.filter (fun s => 50833 ≤ s)

private theorem filter_toFinset_eq (indices : List ℕ) :
    indices.toFinset.filter (fun s => 50833 ≤ s) =
      (indices.filter (fun s => decide (50833 ≤ s))).toFinset := by
  ext s
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]

private theorem higher_list_length :
    (remainingThreeBinaryIndexList.filter (fun s => decide (50833 ≤ s))).length = 160 := by
  decide +kernel

theorem higher_three_binary_indices_card : higherThreeBinaryIndices.card = 160 :=
  (congrArg Finset.card (filter_toFinset_eq remainingThreeBinaryIndexList)).trans
    ((List.toFinset_card_of_nodup (remaining_indices_nodup.filter _)).trans higher_list_length)

#print axioms middle_fermat_witness_of_index
#print axioms higher_three_binary_indices_card

end OMA.Erdos1052Z11NineThreeBinaryMiddleFermatRows
