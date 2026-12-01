import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4186_0 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 7), (1331, .factor 439),
     (161051, .fermat 2), (19487171, .factor 7),
     (2357947691, .factor 14293), (285311670611, .fermat 2),
     (34522712143931, .factor 7), (4177248169415651, .fermat 2),
     (9977430551, .factor 7), (1207269096671, .fermat 2),
     (146079560697191, .factor 13), (17675626844360111, .factor 7),
     (23622252533, .factor 53), (2858292556493, .factor 97),
     (345853399335653, .factor 101), (23622320117, .factor 7),
     (2858300734157, .factor 41), (345854388832997, .factor 307),
     (28798484957, .factor 7), (3484616679797, .factor 17),
     (421638618255437, .fermat 2), (51018272808907877, .factor 7),
     (37727162561, .factor 7), (4564986669881, .factor 367),
     (552363387055601, .factor 13), (66835969833727721, .factor 7),
     (178643795957, .factor 7), (21615899310797, .factor 271),
     (2615523816606437, .fermat 2), (301817304437, .fermat 2),
     (36519893836877, .factor 41), (4418907154262117, .factor 23),
     (1815336459893, .factor 17), (219655711647053, .fermat 2),
     (26578341109293413, .factor 23), (21615899312117, .factor 37),
     (2615523816766157, .factor 461), (22866405852917, .factor 7),
     (2766835108202957, .factor 5651), (2611470804980213, .factor 67),
     (6596844648150713, .factor 127)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_0

theorem lower_terminal_block_checked_4186_1 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_1

end OMA.Erdos1052Z11TerminalWindowAt2458
