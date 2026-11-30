import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

theorem eleven_chain_window_rows_648_672_checked :
    elevenChainWindowCheck 648 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_672_696_checked :
    elevenChainWindowCheck 672 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_696_720_checked :
    elevenChainWindowCheck 696 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11ElevenChainResidueNumeric
