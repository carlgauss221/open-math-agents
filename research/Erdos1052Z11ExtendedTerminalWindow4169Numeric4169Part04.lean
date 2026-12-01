import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4169_16 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock16 = true := by
  refine ⟨[(102661185149785888053729384857929, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_16

theorem terminal_block_checked_4169_17 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock17 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_17

theorem terminal_block_checked_4169_18 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock18 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_18

theorem terminal_block_checked_4169_19 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock19 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_19

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
