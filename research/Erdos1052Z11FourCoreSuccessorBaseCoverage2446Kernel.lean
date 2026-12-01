import Erdos1052Z11FourCoreSuccessorDataCoverage2446

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def fourCoreMixedBaseCovered (p : ℕ) : Bool :=
  if p ≤ fourCoreExteriorLimit2446 / 907039141 then
    fourCoreFreePrimes2446.all (fun f =>
      if p * f ≤ fourCoreExteriorLimit2446 then fourCoreTerminalBaseTree2446.contains (p * f) else true)
  else true


end OMA.Erdos1052Z11FourCoreSuccessorData2446
