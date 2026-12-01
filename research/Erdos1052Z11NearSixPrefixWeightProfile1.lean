import Erdos1052Z11NearSixPrefixWeightBatch1_00
import Erdos1052Z11NearSixPrefixWeightBatch1_01
import Erdos1052Z11NearSixPrefixWeightBatch1_02
import Erdos1052Z11NearSixPrefixWeightBatch1_03
import Erdos1052Z11NearSixPrefixWeightBatch1_04

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows nearHighHeadKeys)

private theorem length_bound_1_00 : (encodedHeadRows 57541523965341613 40509232342592651263 62331255119565671263).length ≤ 98 := by
  decide +kernel

theorem six_prefix_group_checked_1_00 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 62331255119565671263).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_00 (six_prefix_slice_checked_1_00_00)

private theorem length_bound_1_01 : (encodedHeadRows 57541523965341613 40509232342592651263 70243201813508792023).length ≤ 141 := by
  decide +kernel

theorem six_prefix_group_checked_1_01 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 70243201813508792023).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_01 (encoded_head_slice_append (start := 0) (n := 106) (m := 35) six_prefix_slice_checked_1_01_00 (six_prefix_slice_checked_1_01_01))

private theorem length_bound_1_02 : (encodedHeadRows 57541523965341613 40509232342592651263 81018465710462545231).length ≤ 114 := by
  decide +kernel

theorem six_prefix_group_checked_1_02 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 81018465710462545231).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_02 (six_prefix_slice_checked_1_02_00)

private theorem length_bound_1_03 : (encodedHeadRows 57541523965341613 40509232342592651263 104485412229994807747).length ≤ 92 := by
  decide +kernel

theorem six_prefix_group_checked_1_03 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 104485412229994807747).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_03 (six_prefix_slice_checked_1_03_00)

private theorem length_bound_1_04 : (encodedHeadRows 57541523965341613 40509232342592651263 111400390403704158943).length ≤ 122 := by
  decide +kernel

theorem six_prefix_group_checked_1_04 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 111400390403704158943).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_04 (encoded_head_slice_append (start := 0) (n := 105) (m := 17) six_prefix_slice_checked_1_04_00 (six_prefix_slice_checked_1_04_01))

private theorem length_bound_1_05 : (encodedHeadRows 57541523965341613 40509232342592651263 117845041088275939327).length ≤ 282 := by
  decide +kernel

theorem six_prefix_group_checked_1_05 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 117845041088275939327).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_05 (encoded_head_slice_append (start := 0) (n := 63) (m := 219) six_prefix_slice_checked_1_05_00 (encoded_head_slice_append (start := 63) (n := 71) (m := 148) six_prefix_slice_checked_1_05_01 (encoded_head_slice_append (start := 134) (n := 97) (m := 51) six_prefix_slice_checked_1_05_02 (six_prefix_slice_checked_1_05_03))))

private theorem length_bound_1_06 : (encodedHeadRows 57541523965341613 40509232342592651263 177917354031751407391).length ≤ 91 := by
  decide +kernel

theorem six_prefix_group_checked_1_06 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 177917354031751407391).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_06 (six_prefix_slice_checked_1_06_00)

private theorem length_bound_1_07 : (encodedHeadRows 57541523965341613 40509232342592651263 202913604079687311403).length ≤ 66 := by
  decide +kernel

theorem six_prefix_group_checked_1_07 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 202913604079687311403).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_07 (six_prefix_slice_checked_1_07_00)

private theorem length_bound_1_08 : (encodedHeadRows 57541523965341613 40509232342592651263 222800780807521697791).length ≤ 182 := by
  decide +kernel

theorem six_prefix_group_checked_1_08 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 222800780807521697791).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_08 (encoded_head_slice_append (start := 0) (n := 96) (m := 86) six_prefix_slice_checked_1_08_00 (six_prefix_slice_checked_1_08_01))

private theorem length_bound_1_09 : (encodedHeadRows 57541523965341613 40509232342592651263 314422407899058274303).length ≤ 95 := by
  decide +kernel

theorem six_prefix_group_checked_1_09 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 314422407899058274303).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_09 (six_prefix_slice_checked_1_09_00)

private theorem length_bound_1_10 : (encodedHeadRows 57541523965341613 40509232342592651263 342821937246779184127).length ≤ 59 := by
  decide +kernel

theorem six_prefix_group_checked_1_10 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 342821937246779184127).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_10 (six_prefix_slice_checked_1_10_00)

private theorem length_bound_1_11 : (encodedHeadRows 57541523965341613 40509232342592651263 383634630657928331263).length ≤ 155 := by
  decide +kernel

theorem six_prefix_group_checked_1_11 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 383634630657928331263).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_11 (encoded_head_slice_append (start := 0) (n := 99) (m := 56) six_prefix_slice_checked_1_11_00 (six_prefix_slice_checked_1_11_01))

private theorem length_bound_1_12 : (encodedHeadRows 57541523965341613 40509232342592651263 487300670404803166207).length ≤ 77 := by
  decide +kernel

theorem six_prefix_group_checked_1_12 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 487300670404803166207).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_12 (six_prefix_slice_checked_1_12_00)

private theorem length_bound_1_13 : (encodedHeadRows 57541523965341613 40509232342592651263 498650091216252698623).length ≤ 57 := by
  decide +kernel

theorem six_prefix_group_checked_1_13 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 498650091216252698623).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_13 (six_prefix_slice_checked_1_13_00)

private theorem length_bound_1_14 : (encodedHeadRows 57541523965341613 40509232342592651263 527497616439822516223).length ≤ 47 := by
  decide +kernel

theorem six_prefix_group_checked_1_14 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 527497616439822516223).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_14 (six_prefix_slice_checked_1_14_00)

private theorem length_bound_1_15 : (encodedHeadRows 57541523965341613 40509232342592651263 574669824898593973831).length ≤ 5 := by
  decide +kernel

theorem six_prefix_group_checked_1_15 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 574669824898593973831).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_15 (six_prefix_slice_checked_1_15_00)

private theorem length_bound_1_16 : (encodedHeadRows 57541523965341613 40509232342592651263 648147725985517666303).length ≤ 75 := by
  decide +kernel

theorem six_prefix_group_checked_1_16 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 648147725985517666303).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_16 (six_prefix_slice_checked_1_16_00)

private theorem length_bound_1_17 : (encodedHeadRows 57541523965341613 40509232342592651263 842465452428012702013).length ≤ 4 := by
  decide +kernel

theorem six_prefix_group_checked_1_17 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 842465452428012702013).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_17 (six_prefix_slice_checked_1_17_00)

private theorem length_bound_1_18 : (encodedHeadRows 57541523965341613 40509232342592651263 921302829984080986111).length ≤ 27 := by
  decide +kernel

theorem six_prefix_group_checked_1_18 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 921302829984080986111).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_18 (six_prefix_slice_checked_1_18_00)

private theorem length_bound_1_19 : (encodedHeadRows 57541523965341613 40509232342592651263 935394667426513682431).length ≤ 8 := by
  decide +kernel

theorem six_prefix_group_checked_1_19 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 935394667426513682431).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_19 (six_prefix_slice_checked_1_19_00)

private theorem length_bound_1_20 : (encodedHeadRows 57541523965341613 40509232342592651263 942757631008264484863).length ≤ 5 := by
  decide +kernel

theorem six_prefix_group_checked_1_20 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 942757631008264484863).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_20 (six_prefix_slice_checked_1_20_00)

private theorem length_bound_1_21 : (encodedHeadRows 57541523965341613 40509232342592651263 1197513616878056488663).length ≤ 2 := by
  decide +kernel

theorem six_prefix_group_checked_1_21 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 1197513616878056488663).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_21 (six_prefix_slice_checked_1_21_00)

private theorem length_bound_1_22 : (encodedHeadRows 57541523965341613 40509232342592651263 1371287748987116736511).length ≤ 7 := by
  decide +kernel

theorem six_prefix_group_checked_1_22 :
    (nearHighHeadRows 57541523965341613 40509232342592651263 1371287748987116736511).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true :=
  near_six_heads_checked_of_encoded length_bound_1_22 (six_prefix_slice_checked_1_22_00)

private theorem keys_eq : nearHighHeadKeys 57541523965341613 40509232342592651263 = [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by
  decide +kernel

theorem six_prefix_profile_checked_1 {p : ℕ} (hp : p ∈ nearHighHeadKeys 57541523965341613 40509232342592651263) :
    (nearHighHeadRows 57541523965341613 40509232342592651263 p).all (nearSixPrefixHeadCheck 57541523965341613 40509232342592651263) = true := by
  rw [keys_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact six_prefix_group_checked_1_00
  · exact six_prefix_group_checked_1_01
  · exact six_prefix_group_checked_1_02
  · exact six_prefix_group_checked_1_03
  · exact six_prefix_group_checked_1_04
  · exact six_prefix_group_checked_1_05
  · exact six_prefix_group_checked_1_06
  · exact six_prefix_group_checked_1_07
  · exact six_prefix_group_checked_1_08
  · exact six_prefix_group_checked_1_09
  · exact six_prefix_group_checked_1_10
  · exact six_prefix_group_checked_1_11
  · exact six_prefix_group_checked_1_12
  · exact six_prefix_group_checked_1_13
  · exact six_prefix_group_checked_1_14
  · exact six_prefix_group_checked_1_15
  · exact six_prefix_group_checked_1_16
  · exact six_prefix_group_checked_1_17
  · exact six_prefix_group_checked_1_18
  · exact six_prefix_group_checked_1_19
  · exact six_prefix_group_checked_1_20
  · exact six_prefix_group_checked_1_21
  · exact six_prefix_group_checked_1_22

end OMA.Erdos1052Z11NearSixPrefixWeight
