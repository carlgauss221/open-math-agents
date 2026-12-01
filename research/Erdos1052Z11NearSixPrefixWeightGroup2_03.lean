import Erdos1052Z11NearSixPrefixWeightSlice2_03_00
import Erdos1052Z11NearSixPrefixWeightSlice2_03_01

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows)

private theorem length_bound : (encodedHeadRows 57541523968855453 25364273089539473407 314422407899058274303).length ≤ 144 := by
  decide +kernel

theorem six_prefix_group_checked_2_03 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 314422407899058274303).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound (encoded_head_slice_append (start := 0) (n := 79) (m := 65) six_prefix_slice_checked_2_03_00 (six_prefix_slice_checked_2_03_01))

end OMA.Erdos1052Z11NearSixPrefixWeight
