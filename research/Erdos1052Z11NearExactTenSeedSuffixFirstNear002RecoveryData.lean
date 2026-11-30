import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

def firstNearRecovery002SeedRow8 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨8, by decide +kernel⟩

end OMA.Erdos1052Z11NearExactTenSeedTraversal
