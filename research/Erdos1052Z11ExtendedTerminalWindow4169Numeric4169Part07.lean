import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4169_28 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock28 = true := by
  refine ⟨[(125425330273645237158683107233372673, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_28

theorem terminal_block_checked_4169_29 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock29 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_29

theorem terminal_block_checked_4169_30 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock30 = true := by
  refine ⟨[(358013077935063886616738374501793791, .factor 191)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_30

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
