import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4164_28 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock28 = true := by
  refine ⟨[(24876902530480456966342815892717230797, .factor 163)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_28

theorem terminal_block_checked_4164_29 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock29 = true := by
  refine ⟨[(326057797420552760722377079376576501, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_29

theorem terminal_block_checked_4164_30 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock30 = true := by
  refine ⟨[(841000541762116951759111202777134157, .factor 1033)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_30

theorem terminal_block_checked_4164_31 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock31 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_31

end OMA.Erdos1052Z11PairCoreTerminalWindow
