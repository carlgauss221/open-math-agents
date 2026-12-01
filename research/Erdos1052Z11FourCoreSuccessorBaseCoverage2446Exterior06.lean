import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem exteriorBlock18 : (fourCoreExteriorTreeBlock18.toList.all fourCoreTerminalBaseTree2446.contains) = true := by decide +kernel

theorem exteriorBlock19 : (fourCoreExteriorTreeBlock19.toList.all fourCoreTerminalBaseTree2446.contains) = true := by decide +kernel

theorem exteriorBlock20 : (fourCoreExteriorTreeBlock20.toList.all fourCoreTerminalBaseTree2446.contains) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
