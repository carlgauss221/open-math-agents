import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem mixedBlock1Part0 : (((fourCoreExteriorTreeBlock1.toList.drop 0).take 50).all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock1Part1 : (((fourCoreExteriorTreeBlock1.toList.drop 50).take 50).all fourCoreMixedBaseCovered) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
