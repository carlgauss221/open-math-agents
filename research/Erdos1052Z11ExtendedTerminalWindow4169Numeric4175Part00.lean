import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4175_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4175 106182239957518492287378692515280 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 31), (121, .factor 7),
     (14641, .fermat), (1771561, .factor 23),
     (214358881, .factor 7), (25937424601, .factor 8681),
     (3138428376721, .factor 257), (907039141, .factor 23),
     (109751736061, .factor 7), (13279960063381, .fermat),
     (2147477503, .factor 13), (259844777863, .factor 17),
     (31441218121423, .factor 19), (2147483647, .factor 5),
     (259845521287, .factor 5), (31441308075727, .factor 5),
     (2618044087, .factor 5), (316783334527, .factor 5),
     (38330783477767, .factor 5), (3429742051, .factor 11),
     (414998788171, .factor 7), (16240345087, .factor 5),
     (1965081755527, .factor 5), (27437936767, .factor 5),
     (3319990348807, .factor 5), (165030587263, .factor 241),
     (19968701058823, .factor 59), (1965081755647, .factor 5),
     (2078764168447, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4175_0

theorem terminal_block_checked_4175_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4175 106182239957518492287378692515280 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4175_1

theorem terminal_block_checked_4175_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4175 106182239957518492287378692515280 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4175_2

theorem terminal_block_checked_4175_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4175 106182239957518492287378692515280 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4175_3

theorem terminal_block_checked_4175_4 :
    ∃ overrides, checkExtendedTerminalBases4169 4175 106182239957518492287378692515280 overrides
      extendedTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4175_4

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
