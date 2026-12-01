import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4166_16 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock16 = true := by
  refine ⟨[(3794116239010995371191397331369192101, .factor 733)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_16

theorem terminal_block_checked_4166_17 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock17 = true := by
  refine ⟨[(410644789863217936934190937154897, .factor 23)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_17

theorem terminal_block_checked_4166_18 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock18 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_18

theorem terminal_block_checked_4166_19 :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides
      fourCoreTerminalBaseBlock19 = true := by
  refine ⟨[(137718026661486953228886636260489933, .factor 23)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4166_19

end OMA.Erdos1052Z11FourCoreTerminalWindow
