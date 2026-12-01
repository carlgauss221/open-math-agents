import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4168_0 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 5), (1331, .factor 5),
     (161051, .factor 5), (19487171, .factor 5),
     (2357947691, .factor 5), (285311670611, .factor 5),
     (34522712143931, .factor 5), (4177248169415651, .factor 5),
     (9977430551, .factor 5), (1207269096671, .factor 5),
     (146079560697191, .factor 5), (23622252533, .factor 13),
     (2858292556493, .factor 47), (345853399335653, .fermat),
     (23622320117, .factor 7), (2858300734157, .fermat),
     (345854388832997, .factor 23), (28798484957, .factor 7),
     (3484616679797, .fermat), (421638618255437, .factor 1667),
     (37727162561, .factor 5), (4564986669881, .factor 5),
     (552363387055601, .factor 5), (178643795957, .factor 7),
     (21615899310797, .factor 23), (2615523816606437, .factor 13),
     (301817304437, .factor 131), (36519893836877, .factor 13),
     (4418907154262117, .factor 53), (1815336459893, .fermat),
     (219655711647053, .factor 47), (21615899312117, .factor 17),
     (2615523816766157, .factor 113), (22866405852917, .factor 7),
     (2766835108202957, .fermat), (2611470804980213, .factor 31),
     (6596844648150713, .factor 17)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_0

theorem terminal_block_checked_4168_1 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_1

theorem terminal_block_checked_4168_2 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_2

theorem terminal_block_checked_4168_3 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_3

end OMA.Erdos1052Z11FourCoreTerminalWindow
