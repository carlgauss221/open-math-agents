import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4164_16 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock16 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_16

theorem terminal_block_checked_4164_17 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock17 = true := by
  refine ⟨[(18210648393639550559920560797229773, .factor 1223), (213928399691963320699197208257461, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_17

theorem terminal_block_checked_4164_18 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock18 = true := by
  refine ⟨[(353539076479571201942093245186037, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_18

theorem terminal_block_checked_4164_19 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock19 = true := by
  refine ⟨[(855713598820543887223926983076341, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_19

end OMA.Erdos1052Z11PairCoreTerminalWindow
