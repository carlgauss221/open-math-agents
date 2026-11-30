import Erdos1052Z11NearExactTenSeedSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem firstFarther_suffix_slice_003 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 16).take 2).all
      (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedTraversal
