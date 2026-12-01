import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_12161 : BinarySeedBlockCheck 12161 := by decide +kernel
theorem full_binary_row_12203 : BinarySeedBlockCheck 12203 := by decide +kernel
theorem full_binary_row_12409 : BinarySeedBlockCheck 12409 := by decide +kernel
theorem full_binary_row_12457 : BinarySeedBlockCheck 12457 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
