import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_13841 : BinarySeedBlockCheck 13841 := by decide +kernel
theorem full_binary_row_13873 : BinarySeedBlockCheck 13873 := by decide +kernel
theorem full_binary_row_13907 : BinarySeedBlockCheck 13907 := by decide +kernel
theorem full_binary_row_14057 : BinarySeedBlockCheck 14057 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
