import Erdos1052Z11ElevenChainResidueRowsB1
import Erdos1052Z11ElevenChainResidueRowsB2
import Erdos1052Z11ElevenChainResidueRowsB3
import Erdos1052Z11ElevenChainResidueRowsB4
import Erdos1052Z11ElevenChainResidueRowsB5

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

/-- The middle 360 rows of the eleven exponent window pass the residue test. -/
theorem eleven_chain_window_rows_360_720 {i : ℕ}
    (hLo : 360 ≤ i) (hi : i < 720) : elevenChainWindowRow i := by
  by_cases h384 : i < 384
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_360_384_checked
      hLo (by omega)
  by_cases h408 : i < 408
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_384_408_checked
      (by omega) (by omega)
  by_cases h432 : i < 432
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_408_432_checked
      (by omega) (by omega)
  by_cases h456 : i < 456
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_432_456_checked
      (by omega) (by omega)
  by_cases h480 : i < 480
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_456_480_checked
      (by omega) (by omega)
  by_cases h504 : i < 504
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_480_504_checked
      (by omega) (by omega)
  by_cases h528 : i < 528
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_504_528_checked
      (by omega) (by omega)
  by_cases h552 : i < 552
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_528_552_checked
      (by omega) (by omega)
  by_cases h576 : i < 576
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_552_576_checked
      (by omega) (by omega)
  by_cases h600 : i < 600
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_576_600_checked
      (by omega) (by omega)
  by_cases h624 : i < 624
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_600_624_checked
      (by omega) (by omega)
  by_cases h648 : i < 648
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_624_648_checked
      (by omega) (by omega)
  by_cases h672 : i < 672
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_648_672_checked
      (by omega) (by omega)
  by_cases h696 : i < 696
  · exact eleven_chain_window_row_of_check eleven_chain_window_rows_672_696_checked
      (by omega) (by omega)
  exact eleven_chain_window_row_of_check eleven_chain_window_rows_696_720_checked (by omega) (by omega)

#print axioms eleven_chain_window_rows_360_720

end OMA.Erdos1052Z11ElevenChainResidueNumeric
