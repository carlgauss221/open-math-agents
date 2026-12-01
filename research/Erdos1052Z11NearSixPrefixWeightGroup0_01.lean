import Erdos1052Z11NearSixPrefixWeightSlice0_01_00
import Erdos1052Z11NearSixPrefixWeightSlice0_01_01
import Erdos1052Z11NearSixPrefixWeightSlice0_01_02

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows)

private theorem length_bound : (encodedHeadRows 57541523965341613 25364273089539473407 117845041088275939327).length ≤ 369 := by
  decide +kernel

theorem six_prefix_group_checked_0_01 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 117845041088275939327).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound (encoded_head_slice_append (start := 0) (n := 112) (m := 257) six_prefix_slice_checked_0_01_00 (encoded_head_slice_append (start := 112) (n := 93) (m := 164) six_prefix_slice_checked_0_01_01 (six_prefix_slice_checked_0_01_02)))

end OMA.Erdos1052Z11NearSixPrefixWeight
