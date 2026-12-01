import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_13009 : BinarySeedBlockCheck 13009 := by decide +kernel
theorem full_binary_row_13033 : BinarySeedBlockCheck 13033 := by decide +kernel
theorem full_binary_row_13049 : BinarySeedBlockCheck 13049 := by decide +kernel
theorem full_binary_row_13121 : BinarySeedBlockCheck 13121 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
