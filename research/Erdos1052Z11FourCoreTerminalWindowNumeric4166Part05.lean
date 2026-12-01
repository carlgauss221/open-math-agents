import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4166_20 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock20 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_20

theorem terminal_block_checked_4166_21 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock21 = true := by
  refine ⟨[(2850583843623190829388935518968821, .factor 1201)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_21

theorem terminal_block_checked_4166_22 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock22 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_22

theorem terminal_block_checked_4166_23 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock23 = true := by
  refine ⟨[(1343160231499884181060577754636587981, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_23

end OMA.Erdos1052Z11FourCoreTerminalWindow
