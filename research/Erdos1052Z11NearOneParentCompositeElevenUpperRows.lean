import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ08
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ10
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ12
import Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ14

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRows

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenRow)
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ06 (one_parent_composite_eleven_row_6)
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ08 (one_parent_composite_eleven_row_8)
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ10 (one_parent_composite_eleven_row_10)
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ12 (one_parent_composite_eleven_row_12)
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRowsJ14 (one_parent_composite_eleven_row_14)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem rows_six_through_fourteen :
    (List.range' 3 5).all (fun i => oneParentCompositeElevenRow (2 * i)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨hLo,hHi⟩ := List.mem_range'_1.mp hi
  have hCases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact one_parent_composite_eleven_row_6
  · exact one_parent_composite_eleven_row_8
  · exact one_parent_composite_eleven_row_10
  · exact one_parent_composite_eleven_row_12
  · exact one_parent_composite_eleven_row_14

private theorem rows_sixteen :
    (List.range' 8 1).all (fun i => oneParentCompositeElevenRow (2 * i)) = true := by
  decide +kernel

private theorem rows_eighteen_through_twenty_four :
    (List.range' 9 4).all (fun i => oneParentCompositeElevenRow (2 * i)) = true := by
  decide +kernel

private theorem rows_twenty_six_through_forty_two :
    (List.range' 13 9).all (fun i => oneParentCompositeElevenRow (2 * i)) = true := by
  decide +kernel

private theorem upper_rows_checked :
    (List.range' 3 19).all (fun i => oneParentCompositeElevenRow (2 * i)) = true := by
  have hSplit : List.range' 3 19 =
      List.range' 3 5 ++ List.range' 8 1 ++ List.range' 9 4 ++ List.range' 13 9 := by
    decide +kernel
  rw [hSplit]
  simp only [List.all_append, rows_six_through_fourteen, rows_sixteen,
    rows_eighteen_through_twenty_four, rows_twenty_six_through_forty_two, Bool.and_self]

/-- Every even exponent from six through forty-two passes the one-parent check. -/
theorem one_parent_composite_eleven_upper_row_checked {j : ℕ}
    (hjLo : 6 ≤ j) (hjHi : j ≤ 42) (hEven : j % 2 = 0) :
    oneParentCompositeElevenRow j = true := by
  have hIndex : j / 2 ∈ List.range' 3 19 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hRow := List.all_eq_true.mp upper_rows_checked (j / 2) hIndex
  rwa [show 2 * (j / 2) = j by omega] at hRow

#print axioms one_parent_composite_eleven_upper_row_checked

end OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRows
