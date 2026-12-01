import Erdos1052Z11PairCoreSuccessorDataCoverage2446

namespace OMA.Erdos1052Z11PairCoreSuccessorData2446

/-- Enumerate mixed products that lie within the successor cutoff. -/
def pairCoreMixedFor2446 (ps : List ℕ) : List ℕ :=
  ps.flatMap fun p => pairCoreFreeMultipliers2446.filterMap fun f =>
    if p * f ≤ pairCoreExteriorLimit2446 then some (p * f) else none

end OMA.Erdos1052Z11PairCoreSuccessorData2446
