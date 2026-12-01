import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4166_24 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock24 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_24

theorem terminal_block_checked_4166_25 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock25 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_25

theorem terminal_block_checked_4166_26 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock26 = true := by
  refine ⟨[(5921675151716211352563185571795764717, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_26

theorem terminal_block_checked_4166_27 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock27 = true := by
  refine ⟨[(75302573663274298757167211550097733, .factor 601)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_27

end OMA.Erdos1052Z11FourCoreTerminalWindow
