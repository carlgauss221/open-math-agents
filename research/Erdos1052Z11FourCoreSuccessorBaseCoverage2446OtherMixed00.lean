import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem mixedBlock2 : (fourCoreExteriorTreeBlock2.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock3 : (fourCoreExteriorTreeBlock3.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock4 : (fourCoreExteriorTreeBlock4.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock5 : (fourCoreExteriorTreeBlock5.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock6 : (fourCoreExteriorTreeBlock6.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
