import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_4 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_4

theorem terminal_block_checked_4165_5 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock5 = true := by
  refine ⟨[(80308094749429226995768981, .factor 23), (2364374062359404293476956038284177727, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_5

theorem terminal_block_checked_4165_6 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock6 = true := by
  refine ⟨[(336836567459380947626569100018413, .factor 5), (23115513811532748486633187472983, .factor 5),
     (1657108546168995412362788743, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_6

theorem terminal_block_checked_4165_7 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock7 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_7

end OMA.Erdos1052Z11PairCoreTerminalWindow
