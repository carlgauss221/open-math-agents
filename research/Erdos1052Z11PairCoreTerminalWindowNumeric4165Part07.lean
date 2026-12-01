import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_28 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock28 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_28

theorem terminal_block_checked_4165_29 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock29 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_29

theorem terminal_block_checked_4165_30 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock30 = true := by
  refine ⟨[(6780983255730558195648180418335997831, .factor 13)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_30

theorem terminal_block_checked_4165_31 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock31 = true := by
  refine ⟨[(15752529939964855835116913383447163011, .factor 97), (15752575222460828964032792580589729111, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_31

end OMA.Erdos1052Z11PairCoreTerminalWindow
