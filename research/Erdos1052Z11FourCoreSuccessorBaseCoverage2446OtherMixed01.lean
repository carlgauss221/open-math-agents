import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem mixedBlock7 : (fourCoreExteriorTreeBlock7.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock8 : (fourCoreExteriorTreeBlock8.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock9 : (fourCoreExteriorTreeBlock9.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock10 : (fourCoreExteriorTreeBlock10.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock11 : (fourCoreExteriorTreeBlock11.toList.all fourCoreMixedBaseCovered) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
