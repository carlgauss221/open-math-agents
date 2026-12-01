import Erdos1052Z11NearSixPrefixWeightSlice2_04_00

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows)

private theorem length_bound : (encodedHeadRows 57541523968855453 25364273089539473407 342821937246779184127).length ≤ 83 := by
  decide +kernel

theorem six_prefix_group_checked_2_04 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 342821937246779184127).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound (six_prefix_slice_checked_2_04_00)

end OMA.Erdos1052Z11NearSixPrefixWeight
