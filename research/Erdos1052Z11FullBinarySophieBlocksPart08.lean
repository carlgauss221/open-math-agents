import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_13163 : BinarySeedBlockCheck 13163 := by decide +kernel
theorem full_binary_row_13259 : BinarySeedBlockCheck 13259 := by decide +kernel
theorem full_binary_row_13337 : BinarySeedBlockCheck 13337 := by decide +kernel
theorem full_binary_row_13457 : BinarySeedBlockCheck 13457 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
