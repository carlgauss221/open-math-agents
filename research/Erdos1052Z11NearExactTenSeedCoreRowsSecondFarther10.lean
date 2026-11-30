import Erdos1052Z11NearExactTenSeedCoreRowGroups

namespace OMA.Erdos1052Z11NearExactTenSeedCore

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem secondFarther_rows_10 : seedCoreRowGroup 57541523968855453 40509232342592651263 27 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedCore
