import Erdos1052Z11NearSixPrefixWeightSlice2_02_00
import Erdos1052Z11NearSixPrefixWeightSlice2_02_01
import Erdos1052Z11NearSixPrefixWeightSlice2_02_02
import Erdos1052Z11NearSixPrefixWeightSlice2_02_03

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows)

private theorem length_bound : (encodedHeadRows 57541523968855453 25364273089539473407 222800780807521697791).length ≤ 293 := by
  decide +kernel

theorem six_prefix_group_checked_2_02 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 222800780807521697791).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound (encoded_head_slice_append (start := 0) (n := 54) (m := 239) six_prefix_slice_checked_2_02_00 (encoded_head_slice_append (start := 54) (n := 72) (m := 167) six_prefix_slice_checked_2_02_01 (encoded_head_slice_append (start := 126) (n := 108) (m := 59) six_prefix_slice_checked_2_02_02 (six_prefix_slice_checked_2_02_03))))

end OMA.Erdos1052Z11NearSixPrefixWeight
