import Erdos1052Z11NearSixPrefixWeightBatch2_00
import Erdos1052Z11NearSixPrefixWeightBatch2_01
import Erdos1052Z11NearSixPrefixWeightBatch2_02
import Erdos1052Z11NearSixPrefixWeightGroup2_00
import Erdos1052Z11NearSixPrefixWeightGroup2_01
import Erdos1052Z11NearSixPrefixWeightGroup2_02
import Erdos1052Z11NearSixPrefixWeightGroup2_03
import Erdos1052Z11NearSixPrefixWeightGroup2_04
import Erdos1052Z11NearSixPrefixWeightSlice2_05_00
import Erdos1052Z11NearSixPrefixWeightSlice2_05_01

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows nearHighHeadKeys)

private theorem length_bound_2_05 : (encodedHeadRows 57541523968855453 25364273089539473407 383634630657928331263).length ≤ 283 := by
  decide +kernel

theorem six_prefix_group_checked_2_05 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 383634630657928331263).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_05 (encoded_head_slice_append (start := 0) (n := 51) (m := 232) six_prefix_slice_checked_2_05_00 (encoded_head_slice_append (start := 51) (n := 82) (m := 150) six_prefix_slice_checked_2_05_01 (encoded_head_slice_append (start := 133) (n := 104) (m := 46) six_prefix_slice_checked_2_05_02 (six_prefix_slice_checked_2_05_03))))

private theorem length_bound_2_06 : (encodedHeadRows 57541523968855453 25364273089539473407 421232720687428272127).length ≤ 123 := by
  decide +kernel

theorem six_prefix_group_checked_2_06 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 421232720687428272127).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_06 (six_prefix_slice_checked_2_06_00)

private theorem length_bound_2_07 : (encodedHeadRows 57541523968855453 25364273089539473407 487300670404803166207).length ≤ 94 := by
  decide +kernel

theorem six_prefix_group_checked_2_07 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 487300670404803166207).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_07 (six_prefix_slice_checked_2_07_00)

private theorem length_bound_2_08 : (encodedHeadRows 57541523968855453 25364273089539473407 527497616439822516223).length ≤ 67 := by
  decide +kernel

theorem six_prefix_group_checked_2_08 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 527497616439822516223).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_08 (six_prefix_slice_checked_2_08_00)

private theorem length_bound_2_09 : (encodedHeadRows 57541523968855453 25364273089539473407 574669824898593973831).length ≤ 7 := by
  decide +kernel

theorem six_prefix_group_checked_2_09 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 574669824898593973831).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_09 (six_prefix_slice_checked_2_09_00)

private theorem length_bound_2_10 : (encodedHeadRows 57541523968855453 25364273089539473407 648147725985517666303).length ≤ 90 := by
  decide +kernel

theorem six_prefix_group_checked_2_10 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 648147725985517666303).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_10 (six_prefix_slice_checked_2_10_00)

private theorem length_bound_2_11 : (encodedHeadRows 57541523968855453 25364273089539473407 891203123142730227457).length ≤ 4 := by
  decide +kernel

theorem six_prefix_group_checked_2_11 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 891203123142730227457).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_11 (six_prefix_slice_checked_2_11_00)

private theorem length_bound_2_12 : (encodedHeadRows 57541523968855453 25364273089539473407 921302829984080986111).length ≤ 34 := by
  decide +kernel

theorem six_prefix_group_checked_2_12 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 921302829984080986111).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_12 (six_prefix_slice_checked_2_12_00)

private theorem length_bound_2_13 : (encodedHeadRows 57541523968855453 25364273089539473407 935394667426513682431).length ≤ 13 := by
  decide +kernel

theorem six_prefix_group_checked_2_13 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 935394667426513682431).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_13 (six_prefix_slice_checked_2_13_00)

private theorem length_bound_2_14 : (encodedHeadRows 57541523968855453 25364273089539473407 942757631008264484863).length ≤ 6 := by
  decide +kernel

theorem six_prefix_group_checked_2_14 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 942757631008264484863).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_14 (six_prefix_slice_checked_2_14_00)

private theorem length_bound_2_15 : (encodedHeadRows 57541523968855453 25364273089539473407 1197513616878056488663).length ≤ 3 := by
  decide +kernel

theorem six_prefix_group_checked_2_15 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1197513616878056488663).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_15 (six_prefix_slice_checked_2_15_00)

private theorem length_bound_2_16 : (encodedHeadRows 57541523968855453 25364273089539473407 1371287748987116736511).length ≤ 9 := by
  decide +kernel

theorem six_prefix_group_checked_2_16 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1371287748987116736511).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_16 (six_prefix_slice_checked_2_16_00)

private theorem length_bound_2_17 : (encodedHeadRows 57541523968855453 25364273089539473407 1534538522631621049663).length ≤ 4 := by
  decide +kernel

theorem six_prefix_group_checked_2_17 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1534538522631621049663).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_17 (six_prefix_slice_checked_2_17_00)

private theorem length_bound_2_18 : (encodedHeadRows 57541523968855453 25364273089539473407 1545350439897193424527).length ≤ 2 := by
  decide +kernel

theorem six_prefix_group_checked_2_18 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1545350439897193424527).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_18 (six_prefix_slice_checked_2_18_00)

private theorem length_bound_2_19 : (encodedHeadRows 57541523968855453 25364273089539473407 1684930904856882839551).length ≤ 7 := by
  decide +kernel

theorem six_prefix_group_checked_2_19 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1684930904856882839551).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_19 (six_prefix_slice_checked_2_19_00)

private theorem length_bound_2_20 : (encodedHeadRows 57541523968855453 25364273089539473407 1729323243444820508671).length ≤ 1 := by
  decide +kernel

theorem six_prefix_group_checked_2_20 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1729323243444820508671).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_20 (six_prefix_slice_checked_2_20_00)

private theorem length_bound_2_21 : (encodedHeadRows 57541523968855453 25364273089539473407 1994594657339799240703).length ≤ 1 := by
  decide +kernel

theorem six_prefix_group_checked_2_21 :
    (nearHighHeadRows 57541523968855453 25364273089539473407 1994594657339799240703).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_2_21 (six_prefix_slice_checked_2_21_00)

private theorem keys_eq : nearHighHeadKeys 57541523968855453 25364273089539473407 = [117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by
  decide +kernel

theorem six_prefix_profile_checked_2 {p : ℕ} (hp : p ∈ nearHighHeadKeys 57541523968855453 25364273089539473407) :
    (nearHighHeadRows 57541523968855453 25364273089539473407 p).all (nearSixPrefixHeadCheck 57541523968855453 25364273089539473407) = true := by
  rw [keys_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact six_prefix_group_checked_2_00
  · exact six_prefix_group_checked_2_01
  · exact six_prefix_group_checked_2_02
  · exact six_prefix_group_checked_2_03
  · exact six_prefix_group_checked_2_04
  · exact six_prefix_group_checked_2_05
  · exact six_prefix_group_checked_2_06
  · exact six_prefix_group_checked_2_07
  · exact six_prefix_group_checked_2_08
  · exact six_prefix_group_checked_2_09
  · exact six_prefix_group_checked_2_10
  · exact six_prefix_group_checked_2_11
  · exact six_prefix_group_checked_2_12
  · exact six_prefix_group_checked_2_13
  · exact six_prefix_group_checked_2_14
  · exact six_prefix_group_checked_2_15
  · exact six_prefix_group_checked_2_16
  · exact six_prefix_group_checked_2_17
  · exact six_prefix_group_checked_2_18
  · exact six_prefix_group_checked_2_19
  · exact six_prefix_group_checked_2_20
  · exact six_prefix_group_checked_2_21

end OMA.Erdos1052Z11NearSixPrefixWeight
