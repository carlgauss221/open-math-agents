import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 10000

private theorem window_checked_720 :
    elevenChainWindowCheck 720 24 = true := by
  decide +kernel

private theorem window_checked_744 :
    elevenChainWindowCheck 744 24 = true := by
  decide +kernel

private theorem window_checked_768 :
    elevenChainWindowCheck 768 24 = true := by
  decide +kernel

private theorem window_checked_792 :
    elevenChainWindowCheck 792 24 = true := by
  decide +kernel

private theorem window_checked_816 :
    elevenChainWindowCheck 816 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_720_840 {i : ℕ}
    (hLo : 720 ≤ i) (hi : i < 840) : elevenChainWindowRow i := by
  by_cases h0 : i < 744
  · exact eleven_chain_window_row_of_check window_checked_720 hLo h0
  by_cases h1 : i < 768
  · exact eleven_chain_window_row_of_check window_checked_744 (by omega) h1
  by_cases h2 : i < 792
  · exact eleven_chain_window_row_of_check window_checked_768 (by omega) h2
  by_cases h3 : i < 816
  · exact eleven_chain_window_row_of_check window_checked_792 (by omega) h3
  exact eleven_chain_window_row_of_check window_checked_816 (by omega) hi

end OMA.Erdos1052Z11ElevenChainResidueNumeric
