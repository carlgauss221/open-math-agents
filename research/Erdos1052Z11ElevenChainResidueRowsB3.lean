import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

theorem eleven_chain_window_rows_504_528_checked :
    elevenChainWindowCheck 504 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_528_552_checked :
    elevenChainWindowCheck 528 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_552_576_checked :
    elevenChainWindowCheck 552 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11ElevenChainResidueNumeric
