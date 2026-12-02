import Erdos1052Z11NearOneParentCompositeElevenLowRowsZero
import Erdos1052Z11NearOneParentCompositeElevenLowRowsTwo
import Erdos1052Z11NearOneParentCompositeElevenLowRowsFour

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenLowRows

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenRow)
open OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsZero (one_parent_composite_eleven_row_zero)
open OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsTwo (one_parent_composite_eleven_row_two)
open OMA.Erdos1052Z11NearOneParentCompositeElevenLowRowsFour (one_parent_composite_eleven_row_four)

/-- The one-parent residue rows for the three lowest even eleven exponents. -/
theorem one_parent_composite_eleven_low_row_checked {j : ℕ} (hj : j = 0 ∨ j = 2 ∨ j = 4) :
    oneParentCompositeElevenRow j = true := by
  rcases hj with rfl | rfl | rfl
  · exact one_parent_composite_eleven_row_zero
  · exact one_parent_composite_eleven_row_two
  · exact one_parent_composite_eleven_row_four

#print axioms one_parent_composite_eleven_low_row_checked

end OMA.Erdos1052Z11NearOneParentCompositeElevenLowRows
