import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4169_20 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock20 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_20

theorem terminal_block_checked_4169_21 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock21 = true := by
  refine ⟨[(244210954377071366419664365292243431, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_21

theorem terminal_block_checked_4169_22 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock22 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_22

theorem terminal_block_checked_4169_23 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock23 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_23

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
