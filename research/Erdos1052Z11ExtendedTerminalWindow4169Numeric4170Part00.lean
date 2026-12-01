import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4170_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4170 85587711659641451755995068730311914 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 5827), (1331, .factor 7),
     (161051, .factor 19), (19487171, .factor 53),
     (2357947691, .factor 7), (285311670611, .factor 19),
     (34522712143931, .factor 43), (9977430551, .fermat),
     (1207269096671, .factor 7), (146079560697191, .factor 257),
     (23622252533, .fermat), (2858292556493, .factor 613),
     (345853399335653, .factor 31), (23622320117, .fermat),
     (2858300734157, .factor 7), (345854388832997, .fermat),
     (28798484957, .factor 719), (3484616679797, .factor 7),
     (421638618255437, .factor 19), (37727162561, .factor 661),
     (4564986669881, .factor 7), (552363387055601, .factor 11197),
     (178643795957, .factor 19), (21615899310797, .factor 7),
     (301817304437, .factor 13), (36519893836877, .factor 367),
     (1815336459893, .factor 17), (219655711647053, .factor 29),
     (21615899312117, .factor 421), (22866405852917, .factor 19)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4170_0

theorem terminal_block_checked_4170_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4170 85587711659641451755995068730311914 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4170_1

theorem terminal_block_checked_4170_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4170 85587711659641451755995068730311914 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[(4975232916898185332383919228093, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4170_2

theorem terminal_block_checked_4170_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4170 85587711659641451755995068730311914 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4170_3

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
