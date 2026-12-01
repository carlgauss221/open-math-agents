import Erdos1052Z11NearSixPrefixWeightBatch3_00
import Erdos1052Z11NearSixPrefixWeightBatch3_01
import Erdos1052Z11NearSixPrefixWeightBatch3_02
import Erdos1052Z11NearSixPrefixWeightBatch3_03

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows nearHighHeadKeys)

private theorem length_bound_3_00 : (encodedHeadRows 57541523968855453 40509232342592651263 62331255119565671263).length ≤ 87 := by
  decide +kernel

theorem six_prefix_group_checked_3_00 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 62331255119565671263).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_00 (six_prefix_slice_checked_3_00_00)

private theorem length_bound_3_01 : (encodedHeadRows 57541523968855453 40509232342592651263 70243201813508792023).length ≤ 126 := by
  decide +kernel

theorem six_prefix_group_checked_3_01 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 70243201813508792023).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_01 (six_prefix_slice_checked_3_01_00)

private theorem length_bound_3_02 : (encodedHeadRows 57541523968855453 40509232342592651263 81018465710462545231).length ≤ 99 := by
  decide +kernel

theorem six_prefix_group_checked_3_02 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 81018465710462545231).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_02 (six_prefix_slice_checked_3_02_00)

private theorem length_bound_3_03 : (encodedHeadRows 57541523968855453 40509232342592651263 104485412229994807747).length ≤ 79 := by
  decide +kernel

theorem six_prefix_group_checked_3_03 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 104485412229994807747).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_03 (six_prefix_slice_checked_3_03_00)

private theorem length_bound_3_04 : (encodedHeadRows 57541523968855453 40509232342592651263 117845041088275939327).length ≤ 237 := by
  decide +kernel

theorem six_prefix_group_checked_3_04 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 117845041088275939327).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_04 (encoded_head_slice_append (start := 0) (n := 67) (m := 170) six_prefix_slice_checked_3_04_00 (encoded_head_slice_append (start := 67) (n := 89) (m := 81) six_prefix_slice_checked_3_04_01 (six_prefix_slice_checked_3_04_02)))

private theorem length_bound_3_05 : (encodedHeadRows 57541523968855453 40509232342592651263 177917354031751407391).length ≤ 79 := by
  decide +kernel

theorem six_prefix_group_checked_3_05 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 177917354031751407391).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_05 (six_prefix_slice_checked_3_05_00)

private theorem length_bound_3_06 : (encodedHeadRows 57541523968855453 40509232342592651263 202913604079687311403).length ≤ 55 := by
  decide +kernel

theorem six_prefix_group_checked_3_06 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 202913604079687311403).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_06 (six_prefix_slice_checked_3_06_00)

private theorem length_bound_3_07 : (encodedHeadRows 57541523968855453 40509232342592651263 222800780807521697791).length ≤ 149 := by
  decide +kernel

theorem six_prefix_group_checked_3_07 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 222800780807521697791).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_07 (encoded_head_slice_append (start := 0) (n := 126) (m := 23) six_prefix_slice_checked_3_07_00 (six_prefix_slice_checked_3_07_01))

private theorem length_bound_3_08 : (encodedHeadRows 57541523968855453 40509232342592651263 314422407899058274303).length ≤ 75 := by
  decide +kernel

theorem six_prefix_group_checked_3_08 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 314422407899058274303).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_08 (six_prefix_slice_checked_3_08_00)

private theorem length_bound_3_09 : (encodedHeadRows 57541523968855453 40509232342592651263 342821937246779184127).length ≤ 48 := by
  decide +kernel

theorem six_prefix_group_checked_3_09 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 342821937246779184127).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_09 (six_prefix_slice_checked_3_09_00)

private theorem length_bound_3_10 : (encodedHeadRows 57541523968855453 40509232342592651263 383634630657928331263).length ≤ 122 := by
  decide +kernel

theorem six_prefix_group_checked_3_10 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 383634630657928331263).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_10 (six_prefix_slice_checked_3_10_00)

private theorem length_bound_3_11 : (encodedHeadRows 57541523968855453 40509232342592651263 487300670404803166207).length ≤ 57 := by
  decide +kernel

theorem six_prefix_group_checked_3_11 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 487300670404803166207).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_11 (six_prefix_slice_checked_3_11_00)

private theorem length_bound_3_12 : (encodedHeadRows 57541523968855453 40509232342592651263 527497616439822516223).length ≤ 42 := by
  decide +kernel

theorem six_prefix_group_checked_3_12 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 527497616439822516223).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_12 (six_prefix_slice_checked_3_12_00)

private theorem length_bound_3_13 : (encodedHeadRows 57541523968855453 40509232342592651263 574669824898593973831).length ≤ 5 := by
  decide +kernel

theorem six_prefix_group_checked_3_13 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 574669824898593973831).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_13 (six_prefix_slice_checked_3_13_00)

private theorem length_bound_3_14 : (encodedHeadRows 57541523968855453 40509232342592651263 648147725985517666303).length ≤ 63 := by
  decide +kernel

theorem six_prefix_group_checked_3_14 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 648147725985517666303).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_14 (six_prefix_slice_checked_3_14_00)

private theorem length_bound_3_15 : (encodedHeadRows 57541523968855453 40509232342592651263 891203123142730227457).length ≤ 4 := by
  decide +kernel

theorem six_prefix_group_checked_3_15 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 891203123142730227457).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_15 (six_prefix_slice_checked_3_15_00)

private theorem length_bound_3_16 : (encodedHeadRows 57541523968855453 40509232342592651263 921302829984080986111).length ≤ 24 := by
  decide +kernel

theorem six_prefix_group_checked_3_16 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 921302829984080986111).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_16 (six_prefix_slice_checked_3_16_00)

private theorem length_bound_3_17 : (encodedHeadRows 57541523968855453 40509232342592651263 935394667426513682431).length ≤ 8 := by
  decide +kernel

theorem six_prefix_group_checked_3_17 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 935394667426513682431).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_17 (six_prefix_slice_checked_3_17_00)

private theorem length_bound_3_18 : (encodedHeadRows 57541523968855453 40509232342592651263 942757631008264484863).length ≤ 4 := by
  decide +kernel

theorem six_prefix_group_checked_3_18 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 942757631008264484863).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_18 (six_prefix_slice_checked_3_18_00)

private theorem length_bound_3_19 : (encodedHeadRows 57541523968855453 40509232342592651263 1197513616878056488663).length ≤ 2 := by
  decide +kernel

theorem six_prefix_group_checked_3_19 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 1197513616878056488663).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_19 (six_prefix_slice_checked_3_19_00)

private theorem length_bound_3_20 : (encodedHeadRows 57541523968855453 40509232342592651263 1371287748987116736511).length ≤ 6 := by
  decide +kernel

theorem six_prefix_group_checked_3_20 :
    (nearHighHeadRows 57541523968855453 40509232342592651263 1371287748987116736511).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_3_20 (six_prefix_slice_checked_3_20_00)

private theorem keys_eq : nearHighHeadKeys 57541523968855453 40509232342592651263 = [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by
  decide +kernel

theorem six_prefix_profile_checked_3 {p : ℕ} (hp : p ∈ nearHighHeadKeys 57541523968855453 40509232342592651263) :
    (nearHighHeadRows 57541523968855453 40509232342592651263 p).all (nearSixPrefixHeadCheck 57541523968855453 40509232342592651263) = true := by
  rw [keys_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact six_prefix_group_checked_3_00
  · exact six_prefix_group_checked_3_01
  · exact six_prefix_group_checked_3_02
  · exact six_prefix_group_checked_3_03
  · exact six_prefix_group_checked_3_04
  · exact six_prefix_group_checked_3_05
  · exact six_prefix_group_checked_3_06
  · exact six_prefix_group_checked_3_07
  · exact six_prefix_group_checked_3_08
  · exact six_prefix_group_checked_3_09
  · exact six_prefix_group_checked_3_10
  · exact six_prefix_group_checked_3_11
  · exact six_prefix_group_checked_3_12
  · exact six_prefix_group_checked_3_13
  · exact six_prefix_group_checked_3_14
  · exact six_prefix_group_checked_3_15
  · exact six_prefix_group_checked_3_16
  · exact six_prefix_group_checked_3_17
  · exact six_prefix_group_checked_3_18
  · exact six_prefix_group_checked_3_19
  · exact six_prefix_group_checked_3_20

end OMA.Erdos1052Z11NearSixPrefixWeight
