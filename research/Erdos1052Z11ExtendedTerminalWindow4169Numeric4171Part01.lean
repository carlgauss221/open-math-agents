import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4171_4 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_4

theorem terminal_block_checked_4171_5 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock5 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_5

theorem terminal_block_checked_4171_6 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock6 = true := by
  refine ⟨[(1149029490603172917596537311819, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_6

theorem terminal_block_checked_4171_7 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock7 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_7

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
