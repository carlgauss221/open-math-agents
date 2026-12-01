import Erdos1052Z11NearSixPrefixWeightSlice0_03_00
import Erdos1052Z11NearSixPrefixWeightSlice0_03_01
import Erdos1052Z11NearSixPrefixWeightSlice0_03_02
import Erdos1052Z11NearSixPrefixWeightSlice0_03_03
import Erdos1052Z11NearSixPrefixWeightSlice0_03_04

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows)

private theorem length_bound : (encodedHeadRows 57541523965341613 25364273089539473407 222800780807521697791).length ≤ 327 := by
  decide +kernel

theorem six_prefix_group_checked_0_03 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 222800780807521697791).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound (encoded_head_slice_append (start := 0) (n := 53) (m := 274) six_prefix_slice_checked_0_03_00 (encoded_head_slice_append (start := 53) (n := 56) (m := 218) six_prefix_slice_checked_0_03_01 (encoded_head_slice_append (start := 109) (n := 72) (m := 146) six_prefix_slice_checked_0_03_02 (encoded_head_slice_append (start := 181) (n := 137) (m := 9) six_prefix_slice_checked_0_03_03 (six_prefix_slice_checked_0_03_04)))))

end OMA.Erdos1052Z11NearSixPrefixWeight
