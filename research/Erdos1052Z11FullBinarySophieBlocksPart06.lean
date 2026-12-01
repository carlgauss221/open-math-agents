import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_12763 : BinarySeedBlockCheck 12763 := by decide +kernel
theorem full_binary_row_12953 : BinarySeedBlockCheck 12953 := by decide +kernel
theorem full_binary_row_12979 : BinarySeedBlockCheck 12979 := by decide +kernel
theorem full_binary_row_13003 : BinarySeedBlockCheck 13003 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
