import Erdos1052Z11BinarySeedBlocksBelow3778Data

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 30000

theorem full_binary_row_10891 : BinarySeedBlockCheck 10891 := by decide +kernel
theorem full_binary_row_10979 : BinarySeedBlockCheck 10979 := by decide +kernel
theorem full_binary_row_11027 : BinarySeedBlockCheck 11027 := by decide +kernel
theorem full_binary_row_11321 : BinarySeedBlockCheck 11321 := by decide +kernel

end OMA.Erdos1052Z11FullBinarySophieBlocks
