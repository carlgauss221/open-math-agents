import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4169_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 23), (121, .factor 7),
     (14641, .fermat), (1771561, .factor 71),
     (214358881, .factor 7), (25937424601, .fermat),
     (3138428376721, .fermat), (379749833583241, .factor 7),
     (907039141, .factor 13249), (109751736061, .factor 7),
     (13279960063381, .factor 13), (1606875167669101, .fermat),
     (2147477503, .factor 5), (259844777863, .factor 5),
     (31441218121423, .factor 5), (2147483647, .factor 257),
     (259845521287, .factor 7), (31441308075727, .fermat),
     (2618044087, .factor 31), (316783334527, .factor 7),
     (38330783477767, .fermat), (3429742051, .factor 29),
     (414998788171, .factor 7), (50214853368691, .factor 13),
     (16240345087, .fermat), (1965081755527, .factor 7),
     (237774892418767, .factor 17), (27437936767, .factor 1361),
     (3319990348807, .factor 19), (401718832205647, .fermat),
     (165030587263, .factor 5), (19968701058823, .factor 5),
     (2416212828117583, .factor 5), (1965081755647, .factor 23),
     (237774892433287, .factor 131), (2078764168447, .factor 23),
     (251530464382087, .factor 7), (237406436816383, .factor 5),
     (599713149831883, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_0

theorem terminal_block_checked_4169_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[(1616712392089475670107053528351, .factor 53)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_1

theorem terminal_block_checked_4169_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_2

theorem terminal_block_checked_4169_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4169_3

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
