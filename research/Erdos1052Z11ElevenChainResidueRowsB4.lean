import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

theorem eleven_chain_window_rows_576_600_checked :
    elevenChainWindowCheck 576 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_600_624_checked :
    elevenChainWindowCheck 600 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_624_648_checked :
    elevenChainWindowCheck 624 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11ElevenChainResidueNumeric
