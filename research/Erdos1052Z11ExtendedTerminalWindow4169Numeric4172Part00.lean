import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4172_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 5), (1331, .factor 5),
     (161051, .factor 5), (19487171, .factor 5),
     (2357947691, .factor 5), (285311670611, .factor 5),
     (34522712143931, .factor 5), (9977430551, .factor 5),
     (1207269096671, .factor 5), (146079560697191, .factor 5),
     (23622252533, .factor 109), (2858292556493, .factor 1483),
     (23622320117, .factor 3313), (2858300734157, .factor 37),
     (345854388832997, .factor 7), (28798484957, .factor 313),
     (3484616679797, .factor 103), (421638618255437, .factor 7),
     (37727162561, .factor 5), (4564986669881, .factor 5),
     (552363387055601, .factor 5), (178643795957, .factor 13),
     (21615899310797, .factor 59), (301817304437, .fermat),
     (36519893836877, .factor 37), (1815336459893, .factor 7559),
     (219655711647053, .factor 107), (21615899312117, .factor 7321),
     (22866405852917, .factor 13)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_0

theorem terminal_block_checked_4172_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_1

theorem terminal_block_checked_4172_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_2

theorem terminal_block_checked_4172_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[(271547957840653648782602655461, .factor 5), (97811099724978090531542770462781, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_3

theorem terminal_block_checked_4172_4 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_4

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
