import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_12 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock12 = true := by
  refine ⟨[(234731665679345941459231339933, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_12

theorem terminal_block_checked_4165_13 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock13 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_13

theorem terminal_block_checked_4165_14 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock14 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_14

theorem terminal_block_checked_4165_15 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock15 = true := by
  refine ⟨[(234894443361112124082628153340443, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_15

end OMA.Erdos1052Z11PairCoreTerminalWindow
