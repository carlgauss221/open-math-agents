import Erdos1052Z11PairCoreMixedBaseCoverage2446Kernel

namespace OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

theorem pairCoreMixedBlock56Exact2446 :
    pairCoreMixedFor2446 pairCoreMixedExteriorBlock56 = pairCoreMixedBaseBlock56 :=
  beq_iff_eq.mp (by decide +kernel)

end OMA.Erdos1052Z11PairCoreSuccessorData2446
