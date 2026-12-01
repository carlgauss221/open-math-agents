import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem exteriorBlock3 : (fourCoreExteriorTreeBlock3.toList.all fourCoreTerminalBaseTree2446.contains) = true := by decide +kernel

theorem exteriorBlock4 : (fourCoreExteriorTreeBlock4.toList.all fourCoreTerminalBaseTree2446.contains) = true := by decide +kernel

theorem exteriorBlock5 : (fourCoreExteriorTreeBlock5.toList.all fourCoreTerminalBaseTree2446.contains) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
