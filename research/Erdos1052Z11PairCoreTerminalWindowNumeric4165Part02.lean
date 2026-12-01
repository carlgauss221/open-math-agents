import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_8 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_8

theorem terminal_block_checked_4165_9 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock9 = true := by
  refine ⟨[(2875798849259453643417976831, .factor 11)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_9

theorem terminal_block_checked_4165_10 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock10 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_10

theorem terminal_block_checked_4165_11 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock11 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_11

end OMA.Erdos1052Z11PairCoreTerminalWindow
