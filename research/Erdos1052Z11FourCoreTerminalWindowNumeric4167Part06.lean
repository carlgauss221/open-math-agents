import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_24 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock24 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_24

theorem terminal_block_checked_4167_25 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock25 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_25

theorem terminal_block_checked_4167_26 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock26 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_26

theorem terminal_block_checked_4167_27 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock27 = true := by
  refine ⟨[(869954958106161530914964278100361337, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_27

end OMA.Erdos1052Z11FourCoreTerminalWindow
