import Erdos1052Z11NearSixPrefixWeightBatch0_00
import Erdos1052Z11NearSixPrefixWeightBatch0_01
import Erdos1052Z11NearSixPrefixWeightBatch0_02
import Erdos1052Z11NearSixPrefixWeightBatch0_03
import Erdos1052Z11NearSixPrefixWeightGroup0_00
import Erdos1052Z11NearSixPrefixWeightGroup0_01
import Erdos1052Z11NearSixPrefixWeightGroup0_02
import Erdos1052Z11NearSixPrefixWeightGroup0_03
import Erdos1052Z11NearSixPrefixWeightSlice0_04_00
import Erdos1052Z11NearSixPrefixWeightSlice0_04_01
import Erdos1052Z11NearSixPrefixWeightSlice0_06_00

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows nearHighHeadKeys)

private theorem length_bound_0_04 : (encodedHeadRows 57541523965341613 25364273089539473407 314422407899058274303).length ≤ 164 := by
  decide +kernel

theorem six_prefix_group_checked_0_04 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 314422407899058274303).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_04 (encoded_head_slice_append (start := 0) (n := 61) (m := 103) six_prefix_slice_checked_0_04_00 (six_prefix_slice_checked_0_04_01))

private theorem length_bound_0_05 : (encodedHeadRows 57541523965341613 25364273089539473407 342821937246779184127).length ≤ 92 := by
  decide +kernel

theorem six_prefix_group_checked_0_05 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 342821937246779184127).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_05 (six_prefix_slice_checked_0_05_00)

private theorem length_bound_0_06 : (encodedHeadRows 57541523965341613 25364273089539473407 383634630657928331263).length ≤ 341 := by
  decide +kernel

theorem six_prefix_group_checked_0_06 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 383634630657928331263).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_06 (encoded_head_slice_append (start := 0) (n := 45) (m := 296) six_prefix_slice_checked_0_06_00 (encoded_head_slice_append (start := 45) (n := 69) (m := 227) six_prefix_slice_checked_0_06_01 (encoded_head_slice_append (start := 114) (n := 67) (m := 160) six_prefix_slice_checked_0_06_02 (encoded_head_slice_append (start := 181) (n := 108) (m := 52) six_prefix_slice_checked_0_06_03 (six_prefix_slice_checked_0_06_04)))))

private theorem length_bound_0_07 : (encodedHeadRows 57541523965341613 25364273089539473407 421232720687428272127).length ≤ 142 := by
  decide +kernel

theorem six_prefix_group_checked_0_07 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 421232720687428272127).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_07 (six_prefix_slice_checked_0_07_00)

private theorem length_bound_0_08 : (encodedHeadRows 57541523965341613 25364273089539473407 487300670404803166207).length ≤ 117 := by
  decide +kernel

theorem six_prefix_group_checked_0_08 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 487300670404803166207).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_08 (six_prefix_slice_checked_0_08_00)

private theorem length_bound_0_09 : (encodedHeadRows 57541523965341613 25364273089539473407 498650091216252698623).length ≤ 84 := by
  decide +kernel

theorem six_prefix_group_checked_0_09 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 498650091216252698623).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_09 (six_prefix_slice_checked_0_09_00)

private theorem length_bound_0_10 : (encodedHeadRows 57541523965341613 25364273089539473407 527497616439822516223).length ≤ 72 := by
  decide +kernel

theorem six_prefix_group_checked_0_10 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 527497616439822516223).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_10 (six_prefix_slice_checked_0_10_00)

private theorem length_bound_0_11 : (encodedHeadRows 57541523965341613 25364273089539473407 574669824898593973831).length ≤ 6 := by
  decide +kernel

theorem six_prefix_group_checked_0_11 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 574669824898593973831).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_11 (six_prefix_slice_checked_0_11_00)

private theorem length_bound_0_12 : (encodedHeadRows 57541523965341613 25364273089539473407 648147725985517666303).length ≤ 105 := by
  decide +kernel

theorem six_prefix_group_checked_0_12 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 648147725985517666303).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_12 (six_prefix_slice_checked_0_12_00)

private theorem length_bound_0_13 : (encodedHeadRows 57541523965341613 25364273089539473407 842465452428012702013).length ≤ 6 := by
  decide +kernel

theorem six_prefix_group_checked_0_13 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 842465452428012702013).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_13 (six_prefix_slice_checked_0_13_00)

private theorem length_bound_0_14 : (encodedHeadRows 57541523965341613 25364273089539473407 921302829984080986111).length ≤ 38 := by
  decide +kernel

theorem six_prefix_group_checked_0_14 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 921302829984080986111).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_14 (six_prefix_slice_checked_0_14_00)

private theorem length_bound_0_15 : (encodedHeadRows 57541523965341613 25364273089539473407 935394667426513682431).length ≤ 14 := by
  decide +kernel

theorem six_prefix_group_checked_0_15 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 935394667426513682431).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_15 (six_prefix_slice_checked_0_15_00)

private theorem length_bound_0_16 : (encodedHeadRows 57541523965341613 25364273089539473407 942757631008264484863).length ≤ 7 := by
  decide +kernel

theorem six_prefix_group_checked_0_16 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 942757631008264484863).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_16 (six_prefix_slice_checked_0_16_00)

private theorem length_bound_0_17 : (encodedHeadRows 57541523965341613 25364273089539473407 1197513616878056488663).length ≤ 3 := by
  decide +kernel

theorem six_prefix_group_checked_0_17 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1197513616878056488663).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_17 (six_prefix_slice_checked_0_17_00)

private theorem length_bound_0_18 : (encodedHeadRows 57541523965341613 25364273089539473407 1371287748987116736511).length ≤ 10 := by
  decide +kernel

theorem six_prefix_group_checked_0_18 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1371287748987116736511).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_18 (six_prefix_slice_checked_0_18_00)

private theorem length_bound_0_19 : (encodedHeadRows 57541523965341613 25364273089539473407 1534538522631621049663).length ≤ 4 := by
  decide +kernel

theorem six_prefix_group_checked_0_19 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1534538522631621049663).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_19 (six_prefix_slice_checked_0_19_00)

private theorem length_bound_0_20 : (encodedHeadRows 57541523965341613 25364273089539473407 1545350439897193424527).length ≤ 2 := by
  decide +kernel

theorem six_prefix_group_checked_0_20 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1545350439897193424527).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_20 (six_prefix_slice_checked_0_20_00)

private theorem length_bound_0_21 : (encodedHeadRows 57541523965341613 25364273089539473407 1684930904856882839551).length ≤ 10 := by
  decide +kernel

theorem six_prefix_group_checked_0_21 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1684930904856882839551).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_21 (six_prefix_slice_checked_0_21_00)

private theorem length_bound_0_22 : (encodedHeadRows 57541523965341613 25364273089539473407 1729323243444820508671).length ≤ 1 := by
  decide +kernel

theorem six_prefix_group_checked_0_22 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1729323243444820508671).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_22 (six_prefix_slice_checked_0_22_00)

private theorem length_bound_0_23 : (encodedHeadRows 57541523965341613 25364273089539473407 1994594657339799240703).length ≤ 2 := by
  decide +kernel

theorem six_prefix_group_checked_0_23 :
    (nearHighHeadRows 57541523965341613 25364273089539473407 1994594657339799240703).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true :=
  near_six_heads_checked_of_encoded length_bound_0_23 (six_prefix_slice_checked_0_23_00)

private theorem keys_eq : nearHighHeadKeys 57541523965341613 25364273089539473407 = [111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by
  decide +kernel

theorem six_prefix_profile_checked_0 {p : ℕ} (hp : p ∈ nearHighHeadKeys 57541523965341613 25364273089539473407) :
    (nearHighHeadRows 57541523965341613 25364273089539473407 p).all (nearSixPrefixHeadCheck 57541523965341613 25364273089539473407) = true := by
  rw [keys_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact six_prefix_group_checked_0_00
  · exact six_prefix_group_checked_0_01
  · exact six_prefix_group_checked_0_02
  · exact six_prefix_group_checked_0_03
  · exact six_prefix_group_checked_0_04
  · exact six_prefix_group_checked_0_05
  · exact six_prefix_group_checked_0_06
  · exact six_prefix_group_checked_0_07
  · exact six_prefix_group_checked_0_08
  · exact six_prefix_group_checked_0_09
  · exact six_prefix_group_checked_0_10
  · exact six_prefix_group_checked_0_11
  · exact six_prefix_group_checked_0_12
  · exact six_prefix_group_checked_0_13
  · exact six_prefix_group_checked_0_14
  · exact six_prefix_group_checked_0_15
  · exact six_prefix_group_checked_0_16
  · exact six_prefix_group_checked_0_17
  · exact six_prefix_group_checked_0_18
  · exact six_prefix_group_checked_0_19
  · exact six_prefix_group_checked_0_20
  · exact six_prefix_group_checked_0_21
  · exact six_prefix_group_checked_0_22
  · exact six_prefix_group_checked_0_23

end OMA.Erdos1052Z11NearSixPrefixWeight
