import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4164_60 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock60 = true := by
  refine ⟨[(3132116737426725523500536270060539733, .factor 13)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_60

theorem terminal_block_checked_4164_61 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock61 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_61

theorem terminal_block_checked_4164_62 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock62 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_62

theorem terminal_block_checked_4164_63 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock63 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_63

end OMA.Erdos1052Z11PairCoreTerminalWindow
