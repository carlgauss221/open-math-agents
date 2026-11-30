import Erdos1052Z11NearExactTenSeedCoreRowGroups

namespace OMA.Erdos1052Z11NearExactTenSeedCore

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem secondFarther_rows_1 : seedCoreRowGroup 57541523968855453 40509232342592651263 0 1 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedCore
