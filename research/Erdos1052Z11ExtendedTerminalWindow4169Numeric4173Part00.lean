import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4173_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4173 1582784692070660989523386960823696 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 7), (121, .fermat),
     (14641, .factor 23), (1771561, .factor 7),
     (214358881, .factor 881), (25937424601, .factor 577),
     (3138428376721, .factor 7), (379749833583241, .fermat),
     (907039141, .factor 7), (109751736061, .fermat),
     (13279960063381, .factor 71), (2147477503, .factor 5),
     (259844777863, .factor 5), (31441218121423, .factor 5),
     (2147483647, .factor 7), (259845521287, .factor 83),
     (31441308075727, .factor 2287), (2618044087, .factor 7),
     (316783334527, .factor 191), (38330783477767, .factor 4691),
     (3429742051, .factor 7), (414998788171, .fermat),
     (50214853368691, .factor 14827), (16240345087, .factor 7),
     (1965081755527, .factor 421), (27437936767, .fermat),
     (3319990348807, .factor 59), (165030587263, .factor 5),
     (19968701058823, .factor 5), (1965081755647, .factor 31),
     (237774892433287, .fermat), (2078764168447, .factor 7),
     (237406436816383, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4173_0

theorem terminal_block_checked_4173_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4173 1582784692070660989523386960823696 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4173_1

theorem terminal_block_checked_4173_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4173 1582784692070660989523386960823696 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[(627406998753661823172607, .factor 409)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4173_2

theorem terminal_block_checked_4173_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4173 1582784692070660989523386960823696 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4173_3

theorem terminal_block_checked_4173_4 :
    ∃ overrides, checkExtendedTerminalBases4169 4173 1582784692070660989523386960823696 overrides
      extendedTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4173_4

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
