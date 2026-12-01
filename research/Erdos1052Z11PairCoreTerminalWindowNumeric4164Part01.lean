import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4164_4 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_4

theorem terminal_block_checked_4164_5 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock5 = true := by
  refine ⟨[(5164096127038485865164163881533, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_5

theorem terminal_block_checked_4164_6 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock6 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_6

theorem terminal_block_checked_4164_7 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock7 = true := by
  refine ⟨[(53027478772772180144862935123, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_7

end OMA.Erdos1052Z11PairCoreTerminalWindow
