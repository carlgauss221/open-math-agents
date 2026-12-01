import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_32 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock32 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_32

theorem terminal_block_checked_4165_33 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock33 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_33

theorem terminal_block_checked_4165_34 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock34 = true := by
  refine ⟨[(41735398014794860569039509901152042887, .factor 1123)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_34

theorem terminal_block_checked_4165_35 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock35 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_35

end OMA.Erdos1052Z11PairCoreTerminalWindow
