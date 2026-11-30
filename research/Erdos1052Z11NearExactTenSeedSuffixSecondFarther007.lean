import Erdos1052Z11NearExactTenSeedSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem secondFarther_suffix_slice_007 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 40).take 15).all
      (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedTraversal
