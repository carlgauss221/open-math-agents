import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4166_8 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_8

theorem terminal_block_checked_4166_9 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock9 = true := by
  refine ⟨[(20219396920793023141498949884283621, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_9

theorem terminal_block_checked_4166_10 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock10 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_10

theorem terminal_block_checked_4166_11 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock11 = true := by
  refine ⟨[(1127523268430101293749621420113613, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_11

end OMA.Erdos1052Z11FourCoreTerminalWindow
