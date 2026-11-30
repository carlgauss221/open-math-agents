import Erdos1052Z11NearExactTenSeedCoreRowGroups

namespace OMA.Erdos1052Z11NearExactTenSeedCore

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem secondNear_rows_12 : seedCoreRowGroup 57541523968855453 25364273089539473407 44 55 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedCore
