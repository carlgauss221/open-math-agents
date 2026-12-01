import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem mixedBlock12 : (fourCoreExteriorTreeBlock12.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock13 : (fourCoreExteriorTreeBlock13.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock14 : (fourCoreExteriorTreeBlock14.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock15 : (fourCoreExteriorTreeBlock15.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock16 : (fourCoreExteriorTreeBlock16.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
