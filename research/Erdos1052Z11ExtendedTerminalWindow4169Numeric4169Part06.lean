import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4169_24 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock24 = true := by
  refine ⟨[(16585215090171292098916789066009327, .factor 19)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_24

theorem terminal_block_checked_4169_25 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock25 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_25

theorem terminal_block_checked_4169_26 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock26 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_26

theorem terminal_block_checked_4169_27 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock27 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_27

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
