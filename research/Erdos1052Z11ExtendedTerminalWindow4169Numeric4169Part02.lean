import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4169_8 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_8

theorem terminal_block_checked_4169_9 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock9 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_9

theorem terminal_block_checked_4169_10 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock10 = true := by
  refine ⟨[(722359797177141401448948759607, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_10

theorem terminal_block_checked_4169_11 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock11 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_11

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
