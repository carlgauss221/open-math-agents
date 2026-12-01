import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4164_0 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 5), (1331, .factor 5),
     (161051, .factor 5), (19487171, .factor 5),
     (2357947691, .factor 5), (285311670611, .factor 5),
     (34522712143931, .factor 5), (4177248169415651, .factor 5),
     (9977430551, .factor 5), (1207269096671, .factor 5),
     (146079560697191, .factor 5), (17675626844360111, .factor 5),
     (23622252533, .factor 67), (2858292556493, .fermat),
     (345853399335653, .factor 13), (41848261319614013, .fermat),
     (23622320117, .factor 23), (2858300734157, .factor 7),
     (345854388832997, .factor 4733), (41848381048792637, .factor 41),
     (28798484957, .factor 19), (3484616679797, .factor 7),
     (421638618255437, .factor 443), (51018272808907877, .factor 19),
     (37727162561, .factor 5), (4564986669881, .factor 5),
     (552363387055601, .factor 5), (66835969833727721, .factor 5),
     (178643795957, .factor 59), (21615899310797, .factor 7),
     (2615523816606437, .factor 167), (301817304437, .factor 2039),
     (36519893836877, .fermat), (4418907154262117, .factor 23),
     (1815336459893, .factor 29), (219655711647053, .factor 41),
     (26578341109293413, .factor 23), (21615899312117, .factor 1559),
     (2615523816766157, .factor 79), (22866405852917, .fermat),
     (2766835108202957, .factor 7), (2611470804980213, .factor 7),
     (6596844648150713, .factor 41)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_0

theorem terminal_block_checked_4164_1 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_1

theorem terminal_block_checked_4164_2 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_2

theorem terminal_block_checked_4164_3 :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides
      pairCoreTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4164_3

end OMA.Erdos1052Z11PairCoreTerminalWindow
