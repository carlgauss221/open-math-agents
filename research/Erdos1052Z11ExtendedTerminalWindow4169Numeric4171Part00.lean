import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4171_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 431), (121, .factor 23),
     (14641, .factor 7), (1771561, .fermat),
     (214358881, .factor 89), (25937424601, .factor 7),
     (3138428376721, .factor 31), (379749833583241, .fermat),
     (907039141, .fermat), (109751736061, .factor 13),
     (13279960063381, .factor 7), (2147477503, .factor 11),
     (259844777863, .factor 67), (31441218121423, .factor 13),
     (2147483647, .factor 5), (259845521287, .factor 5),
     (31441308075727, .factor 5), (2618044087, .factor 5),
     (316783334527, .factor 5), (38330783477767, .factor 5),
     (3429742051, .factor 43), (414998788171, .factor 13),
     (50214853368691, .factor 7), (16240345087, .factor 5),
     (1965081755527, .factor 5), (237774892418767, .factor 5),
     (27437936767, .factor 5), (3319990348807, .factor 5),
     (401718832205647, .factor 5), (165030587263, .factor 127),
     (19968701058823, .factor 587), (1965081755647, .factor 5),
     (237774892433287, .factor 5), (2078764168447, .factor 5),
     (251530464382087, .factor 5), (237406436816383, .factor 73),
     (599713149831883, .factor 23)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_0

theorem terminal_block_checked_4171_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_1

theorem terminal_block_checked_4171_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_2

theorem terminal_block_checked_4171_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[(241514008950883201660047547, .factor 5), (8169883094490750468410167, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4171_3

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
