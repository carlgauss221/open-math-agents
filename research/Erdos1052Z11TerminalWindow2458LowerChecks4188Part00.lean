import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4188_0 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 5), (1331, .factor 5),
     (161051, .factor 5), (19487171, .factor 5),
     (2357947691, .factor 5), (285311670611, .factor 5),
     (34522712143931, .factor 5), (4177248169415651, .factor 5),
     (9977430551, .factor 5), (1207269096671, .factor 5),
     (146079560697191, .factor 5), (23622252533, .factor 131),
     (2858292556493, .factor 167), (345853399335653, .factor 13),
     (23622320117, .factor 1129), (2858300734157, .factor 7),
     (345854388832997, .factor 97), (28798484957, .factor 37),
     (3484616679797, .factor 7), (421638618255437, .factor 19),
     (37727162561, .factor 5), (4564986669881, .factor 5),
     (552363387055601, .factor 5), (178643795957, .factor 19),
     (21615899310797, .factor 7), (2615523816606437, .fermat 2),
     (301817304437, .factor 47), (36519893836877, .factor 29),
     (4418907154262117, .factor 5527), (1815336459893, .factor 43),
     (219655711647053, .factor 1019), (21615899312117, .factor 103),
     (2615523816766157, .factor 19), (22866405852917, .factor 19),
     (2766835108202957, .factor 7), (2611470804980213, .factor 7),
     (6596844648150713, .fermat 2)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_0

theorem lower_terminal_block_checked_4188_1 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock1 = true := by
  refine ⟨[(20558810942196884819447090699, .factor 1229)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_1

theorem lower_terminal_block_checked_4188_2 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_2

theorem lower_terminal_block_checked_4188_3 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_3

end OMA.Erdos1052Z11TerminalWindowAt2458
