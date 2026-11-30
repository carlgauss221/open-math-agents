import Erdos1052Z11ElevenChainResidueRowsA1
import Erdos1052Z11ElevenChainResidueRowsA2
import Erdos1052Z11ElevenChainResidueRowsA3
import Erdos1052Z11ElevenChainResidueRowsA4

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

/-- Check every exponent row with index below 360. -/
theorem eleven_chain_window_rows_0_360 {i : ℕ} (hi : i < 360) : elevenChainWindowRow i := by
  by_cases hFirst : i < 90
  · exact eleven_chain_window_rows_0_90 hFirst
  by_cases hSecond : i < 180
  · exact eleven_chain_window_rows_90_180 (by omega) hSecond
  by_cases hThird : i < 270
  · exact eleven_chain_window_rows_180_270 (by omega) hThird
  exact eleven_chain_window_rows_270_360 (by omega) hi

#print axioms eleven_chain_window_rows_0_360

end OMA.Erdos1052Z11ElevenChainResidueNumeric
