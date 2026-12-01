import Erdos1052Z11ExtendedTerminalWindow4169NumericBase
import Erdos1052Z11ExtendedSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4172_5 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock5 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_5

theorem terminal_block_checked_4172_6 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock6 = true := by
  refine ⟨[(673671139623737862031831331024231, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_6

theorem terminal_block_checked_4172_7 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock7 = true := by
  refine ⟨[(2276330743027408614725513311165211, .factor 5), (328941960562727232038590480373, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_7

theorem terminal_block_checked_4172_8 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_8

theorem terminal_block_checked_4172_9 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock9 = true := by
  refine ⟨[(244971348190713353826530826844877, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_9

theorem terminal_block_checked_4172_10 :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides
      extendedTerminalBaseBlock10 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4172_10

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
