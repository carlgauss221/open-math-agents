import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4174_0 :
    ∃ overrides, checkExtendedTerminalBases4169 4174 791392346035330494761693480411848 overrides
      extendedTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 7), (1331, .factor 107),
     (161051, .factor 139), (19487171, .factor 7),
     (2357947691, .factor 127), (285311670611, .fermat),
     (34522712143931, .factor 7), (9977430551, .factor 7),
     (1207269096671, .factor 10427), (23622252533, .factor 641),
     (2858292556493, .factor 53), (23622320117, .factor 7),
     (2858300734157, .factor 4507), (28798484957, .factor 7),
     (3484616679797, .fermat), (37727162561, .factor 7),
     (4564986669881, .fermat), (178643795957, .factor 7),
     (21615899310797, .factor 2039), (301817304437, .factor 1033),
     (36519893836877, .factor 659), (1815336459893, .factor 43),
     (21615899312117, .factor 2333), (22866405852917, .factor 7),
     (4633559988356427647717, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4174_0

theorem terminal_block_checked_4174_1 :
    ∃ overrides, checkExtendedTerminalBases4169 4174 791392346035330494761693480411848 overrides
      extendedTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4174_1

theorem terminal_block_checked_4174_2 :
    ∃ overrides, checkExtendedTerminalBases4169 4174 791392346035330494761693480411848 overrides
      extendedTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4174_2

theorem terminal_block_checked_4174_3 :
    ∃ overrides, checkExtendedTerminalBases4169 4174 791392346035330494761693480411848 overrides
      extendedTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4174_3

theorem terminal_block_checked_4174_4 :
    ∃ overrides, checkExtendedTerminalBases4169 4174 791392346035330494761693480411848 overrides
      extendedTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4174_4

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
