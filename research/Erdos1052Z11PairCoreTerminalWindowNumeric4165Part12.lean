import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_53 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock53 = true := by
  refine ⟨[(1810435382517111077650745184485497, .factor 29)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_53

theorem terminal_block_checked_4165_54 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock54 = true := by
  refine ⟨[(423811447964050116344821292121815341, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_54

theorem terminal_block_checked_4165_55 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock55 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_55

theorem terminal_block_checked_4165_56 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock56 = true := by
  refine ⟨[(18297024432832982117487723163073106097, .factor 23)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_56

end OMA.Erdos1052Z11PairCoreTerminalWindow
