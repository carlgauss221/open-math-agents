import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_11939 : BinarySeedBlockCheck 11939 := by decide +kernel
theorem full_binary_row_11969 : BinarySeedBlockCheck 11969 := by decide +kernel
theorem full_binary_row_11971 : BinarySeedBlockCheck 11971 := by decide +kernel
theorem full_binary_row_12043 : BinarySeedBlockCheck 12043 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
