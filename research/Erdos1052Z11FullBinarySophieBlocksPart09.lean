import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_13619 : BinarySeedBlockCheck 13619 := by decide +kernel
theorem full_binary_row_13633 : BinarySeedBlockCheck 13633 := by decide +kernel
theorem full_binary_row_13723 : BinarySeedBlockCheck 13723 := by decide +kernel
theorem full_binary_row_13763 : BinarySeedBlockCheck 13763 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
