import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem mixedBlock0Part4 : (((fourCoreExteriorTreeBlock0.toList.drop 200).take 50).all fourCoreMixedBaseCovered) = true := by decide +kernel

theorem mixedBlock0Part5 : (((fourCoreExteriorTreeBlock0.toList.drop 250).take 50).all fourCoreMixedBaseCovered) = true := by decide +kernel

end OMA.Erdos1052Z11FourCoreSuccessorData2446
