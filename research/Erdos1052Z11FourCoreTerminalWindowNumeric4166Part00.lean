import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4166_0 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock0 = true := by
  refine ⟨[(11, .fermat), (1331, .factor 919),
     (161051, .factor 7), (19487171, .factor 1709),
     (2357947691, .fermat), (285311670611, .factor 7),
     (34522712143931, .factor 107), (4177248169415651, .factor 283),
     (9977430551, .factor 13), (1207269096671, .factor 61),
     (146079560697191, .factor 7), (17675626844360111, .factor 61),
     (23622252533, .fermat), (2858292556493, .factor 13),
     (345853399335653, .factor 2447), (23622320117, .factor 131),
     (2858300734157, .factor 23), (345854388832997, .factor 7),
     (28798484957, .factor 1583), (3484616679797, .fermat),
     (421638618255437, .factor 7), (37727162561, .factor 13),
     (4564986669881, .fermat), (552363387055601, .factor 7),
     (178643795957, .factor 23), (21615899310797, .factor 631),
     (2615523816606437, .factor 7), (301817304437, .factor 13613),
     (36519893836877, .factor 41), (4418907154262117, .factor 13),
     (1815336459893, .factor 19), (219655711647053, .fermat),
     (26578341109293413, .factor 977), (21615899312117, .factor 73),
     (2615523816766157, .fermat), (22866405852917, .fermat),
     (2766835108202957, .fermat), (2611470804980213, .factor 131),
     (6596844648150713, .fermat)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_0

theorem terminal_block_checked_4166_1 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock1 = true := by
  refine ⟨[(604860243231682708391285351827264493, .factor 67)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_1

theorem terminal_block_checked_4166_2 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock2 = true := by
  refine ⟨[(244972049061367961910267597853397, .factor 1223), (764679125996411589949666135662251, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_2

theorem terminal_block_checked_4166_3 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_3

end OMA.Erdos1052Z11FourCoreTerminalWindow
