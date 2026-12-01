import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_10529 : BinarySeedBlockCheck 10529 := by decide +kernel
theorem full_binary_row_10651 : BinarySeedBlockCheck 10651 := by decide +kernel
theorem full_binary_row_10667 : BinarySeedBlockCheck 10667 := by decide +kernel
theorem full_binary_row_10889 : BinarySeedBlockCheck 10889 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
