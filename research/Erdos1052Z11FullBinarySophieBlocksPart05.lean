import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_12539 : BinarySeedBlockCheck 12539 := by decide +kernel
theorem full_binary_row_12553 : BinarySeedBlockCheck 12553 := by decide +kernel
theorem full_binary_row_12569 : BinarySeedBlockCheck 12569 := by decide +kernel
theorem full_binary_row_12713 : BinarySeedBlockCheck 12713 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
