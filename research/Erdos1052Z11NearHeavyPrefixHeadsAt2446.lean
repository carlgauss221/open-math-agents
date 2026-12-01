import Batteries.Tactic.OpenPrivate
import Erdos1052Z11NearHeavyPrefixHeadsAt2446DataCounts
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_00
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_01
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_02
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_03
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_04
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_05
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_06
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_07
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_08
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_09
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_10
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_11
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_12
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_13
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_14
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_15
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_00
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_01
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_02
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_03
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_04
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_05
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_06
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_07
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_08
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_09
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_10
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_11
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_12
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_13
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_14
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_15
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_00
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_01
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_02
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_03
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_04
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_05
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_06
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_07
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_08
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_09
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_10
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_11
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_00
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_01
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_02
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_03
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_04
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_05
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_06
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_07
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_08
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_09
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_10
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_11
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows3_12

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open private exact_second_mem exact_third_mem exact_fourth_mem from Erdos1052Z11NearHeavyPrefixHeadsAt2446ComputedCoverage

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem near_head_pair_eq_profile0 {p q : ℕ}
    (hp : p ∈ nearMinimumCandidateList 57541523965341613 25364273089539473407)
    (hq : q ∈ exactSecondChoicesAt2446 57541523965341613 25364273089539473407 p) :
    computedHighRowsAtSecond 57541523965341613 25364273089539473407 p q = decodedHighRowsAtSecond 57541523965341613 25364273089539473407 p q := by
  change p ∈ [111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 111400390403704158943 q 33
      near_head_bridge_0_00_len near_head_bridge_0_00_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 117845041088275939327 q 40
      near_head_bridge_0_01_len near_head_bridge_0_01_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 177917354031751407391 q 43
      near_head_bridge_0_02_len near_head_bridge_0_02_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 222800780807521697791 q 41
      near_head_bridge_0_03_len near_head_bridge_0_03_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 314422407899058274303 q 35
      near_head_bridge_0_04_len near_head_bridge_0_04_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 342821937246779184127 q 32
      near_head_bridge_0_05_len near_head_bridge_0_05_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 383634630657928331263 q 35
      near_head_bridge_0_06_len near_head_bridge_0_06_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 421232720687428272127 q 32
      near_head_bridge_0_07_len near_head_bridge_0_07_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 487300670404803166207 q 29
      near_head_bridge_0_08_len near_head_bridge_0_08_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 498650091216252698623 q 28
      near_head_bridge_0_09_len near_head_bridge_0_09_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 527497616439822516223 q 28
      near_head_bridge_0_10_len near_head_bridge_0_10_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 574669824898593973831 q 24
      near_head_bridge_0_11_len near_head_bridge_0_11_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 648147725985517666303 q 29
      near_head_bridge_0_12_len near_head_bridge_0_12_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 842465452428012702013 q 24
      near_head_bridge_0_13_len near_head_bridge_0_13_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 921302829984080986111 q 23
      near_head_bridge_0_14_len near_head_bridge_0_14_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 935394667426513682431 q 22
      near_head_bridge_0_15_len near_head_bridge_0_15_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 942757631008264484863 q 23
      near_head_bridge_0_16_len near_head_bridge_0_16_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1197513616878056488663 q 19
      near_head_bridge_0_17_len near_head_bridge_0_17_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1371287748987116736511 q 19
      near_head_bridge_0_18_len near_head_bridge_0_18_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1534538522631621049663 q 19
      near_head_bridge_0_19_len near_head_bridge_0_19_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1545350439897193424527 q 18
      near_head_bridge_0_20_len near_head_bridge_0_20_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1684930904856882839551 q 18
      near_head_bridge_0_21_len near_head_bridge_0_21_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1729323243444820508671 q 17
      near_head_bridge_0_22_len near_head_bridge_0_22_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 1994594657339799240703 q 16
      near_head_bridge_0_23_len near_head_bridge_0_23_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 2190080839788595206463 q 13
      near_head_bridge_0_24_len near_head_bridge_0_24_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 2450808588881491496767 q 12
      near_head_bridge_0_25_len near_head_bridge_0_25_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 2721148123422585257983 q 11
      near_head_bridge_0_26_len near_head_bridge_0_26_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 25364273089539473407 3011361496229313396223 q 9
      near_head_bridge_0_27_len near_head_bridge_0_27_all hq

private theorem near_head_pair_eq_profile1 {p q : ℕ}
    (hp : p ∈ nearMinimumCandidateList 57541523965341613 40509232342592651263)
    (hq : q ∈ exactSecondChoicesAt2446 57541523965341613 40509232342592651263 p) :
    computedHighRowsAtSecond 57541523965341613 40509232342592651263 p q = decodedHighRowsAtSecond 57541523965341613 40509232342592651263 p q := by
  change p ∈ [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 62331255119565671263 q 33
      near_head_bridge_1_00_len near_head_bridge_1_00_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 70243201813508792023 q 42
      near_head_bridge_1_01_len near_head_bridge_1_01_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 81018465710462545231 q 38
      near_head_bridge_1_02_len near_head_bridge_1_02_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 104485412229994807747 q 31
      near_head_bridge_1_03_len near_head_bridge_1_03_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 111400390403704158943 q 35
      near_head_bridge_1_04_len near_head_bridge_1_04_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 117845041088275939327 q 38
      near_head_bridge_1_05_len near_head_bridge_1_05_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 177917354031751407391 q 37
      near_head_bridge_1_06_len near_head_bridge_1_06_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 202913604079687311403 q 29
      near_head_bridge_1_07_len near_head_bridge_1_07_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 222800780807521697791 q 35
      near_head_bridge_1_08_len near_head_bridge_1_08_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 314422407899058274303 q 31
      near_head_bridge_1_09_len near_head_bridge_1_09_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 342821937246779184127 q 29
      near_head_bridge_1_10_len near_head_bridge_1_10_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 383634630657928331263 q 31
      near_head_bridge_1_11_len near_head_bridge_1_11_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 487300670404803166207 q 25
      near_head_bridge_1_12_len near_head_bridge_1_12_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 498650091216252698623 q 24
      near_head_bridge_1_13_len near_head_bridge_1_13_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 527497616439822516223 q 25
      near_head_bridge_1_14_len near_head_bridge_1_14_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 574669824898593973831 q 19
      near_head_bridge_1_15_len near_head_bridge_1_15_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 648147725985517666303 q 24
      near_head_bridge_1_16_len near_head_bridge_1_16_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 842465452428012702013 q 21
      near_head_bridge_1_17_len near_head_bridge_1_17_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 921302829984080986111 q 20
      near_head_bridge_1_18_len near_head_bridge_1_18_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 935394667426513682431 q 19
      near_head_bridge_1_19_len near_head_bridge_1_19_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 942757631008264484863 q 19
      near_head_bridge_1_20_len near_head_bridge_1_20_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 1197513616878056488663 q 17
      near_head_bridge_1_21_len near_head_bridge_1_21_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 1360574061077725959937 q 14
      near_head_bridge_1_22_len near_head_bridge_1_22_all hq
  · exact @near_head_pair_eq_of_range 57541523965341613 40509232342592651263 1371287748987116736511 q 17
      near_head_bridge_1_23_len near_head_bridge_1_23_all hq

private theorem near_head_pair_eq_profile2 {p q : ℕ}
    (hp : p ∈ nearMinimumCandidateList 57541523968855453 25364273089539473407)
    (hq : q ∈ exactSecondChoicesAt2446 57541523968855453 25364273089539473407 p) :
    computedHighRowsAtSecond 57541523968855453 25364273089539473407 p q = decodedHighRowsAtSecond 57541523968855453 25364273089539473407 p q := by
  change p ∈ [117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 117845041088275939327 q 36
      near_head_bridge_2_00_len near_head_bridge_2_00_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 177917354031751407391 q 40
      near_head_bridge_2_01_len near_head_bridge_2_01_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 222800780807521697791 q 38
      near_head_bridge_2_02_len near_head_bridge_2_02_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 314422407899058274303 q 31
      near_head_bridge_2_03_len near_head_bridge_2_03_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 342821937246779184127 q 28
      near_head_bridge_2_04_len near_head_bridge_2_04_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 383634630657928331263 q 31
      near_head_bridge_2_05_len near_head_bridge_2_05_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 421232720687428272127 q 29
      near_head_bridge_2_06_len near_head_bridge_2_06_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 487300670404803166207 q 25
      near_head_bridge_2_07_len near_head_bridge_2_07_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 527497616439822516223 q 25
      near_head_bridge_2_08_len near_head_bridge_2_08_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 574669824898593973831 q 20
      near_head_bridge_2_09_len near_head_bridge_2_09_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 648147725985517666303 q 26
      near_head_bridge_2_10_len near_head_bridge_2_10_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 891203123142730227457 q 20
      near_head_bridge_2_11_len near_head_bridge_2_11_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 921302829984080986111 q 21
      near_head_bridge_2_12_len near_head_bridge_2_12_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 935394667426513682431 q 20
      near_head_bridge_2_13_len near_head_bridge_2_13_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 942757631008264484863 q 21
      near_head_bridge_2_14_len near_head_bridge_2_14_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1197513616878056488663 q 17
      near_head_bridge_2_15_len near_head_bridge_2_15_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1371287748987116736511 q 17
      near_head_bridge_2_16_len near_head_bridge_2_16_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1534538522631621049663 q 17
      near_head_bridge_2_17_len near_head_bridge_2_17_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1545350439897193424527 q 16
      near_head_bridge_2_18_len near_head_bridge_2_18_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1684930904856882839551 q 16
      near_head_bridge_2_19_len near_head_bridge_2_19_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1729323243444820508671 q 15
      near_head_bridge_2_20_len near_head_bridge_2_20_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 1994594657339799240703 q 14
      near_head_bridge_2_21_len near_head_bridge_2_21_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 2190080839788595206463 q 12
      near_head_bridge_2_22_len near_head_bridge_2_22_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 2721148123422585257983 q 10
      near_head_bridge_2_23_len near_head_bridge_2_23_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 25364273089539473407 3011361496229313396223 q 8
      near_head_bridge_2_24_len near_head_bridge_2_24_all hq

private theorem near_head_pair_eq_profile3 {p q : ℕ}
    (hp : p ∈ nearMinimumCandidateList 57541523968855453 40509232342592651263)
    (hq : q ∈ exactSecondChoicesAt2446 57541523968855453 40509232342592651263 p) :
    computedHighRowsAtSecond 57541523968855453 40509232342592651263 p q = decodedHighRowsAtSecond 57541523968855453 40509232342592651263 p q := by
  change p ∈ [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 62331255119565671263 q 31
      near_head_bridge_3_00_len near_head_bridge_3_00_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 70243201813508792023 q 39
      near_head_bridge_3_01_len near_head_bridge_3_01_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 81018465710462545231 q 35
      near_head_bridge_3_02_len near_head_bridge_3_02_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 104485412229994807747 q 28
      near_head_bridge_3_03_len near_head_bridge_3_03_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 117845041088275939327 q 36
      near_head_bridge_3_04_len near_head_bridge_3_04_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 177917354031751407391 q 35
      near_head_bridge_3_05_len near_head_bridge_3_05_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 202913604079687311403 q 27
      near_head_bridge_3_06_len near_head_bridge_3_06_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 222800780807521697791 q 33
      near_head_bridge_3_07_len near_head_bridge_3_07_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 314422407899058274303 q 29
      near_head_bridge_3_08_len near_head_bridge_3_08_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 342821937246779184127 q 27
      near_head_bridge_3_09_len near_head_bridge_3_09_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 383634630657928331263 q 29
      near_head_bridge_3_10_len near_head_bridge_3_10_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 487300670404803166207 q 22
      near_head_bridge_3_11_len near_head_bridge_3_11_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 527497616439822516223 q 23
      near_head_bridge_3_12_len near_head_bridge_3_12_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 574669824898593973831 q 16
      near_head_bridge_3_13_len near_head_bridge_3_13_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 648147725985517666303 q 22
      near_head_bridge_3_14_len near_head_bridge_3_14_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 891203123142730227457 q 17
      near_head_bridge_3_15_len near_head_bridge_3_15_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 921302829984080986111 q 18
      near_head_bridge_3_16_len near_head_bridge_3_16_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 935394667426513682431 q 17
      near_head_bridge_3_17_len near_head_bridge_3_17_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 942757631008264484863 q 17
      near_head_bridge_3_18_len near_head_bridge_3_18_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 1197513616878056488663 q 15
      near_head_bridge_3_19_len near_head_bridge_3_19_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 1360574061077725959937 q 12
      near_head_bridge_3_20_len near_head_bridge_3_20_all hq
  · exact @near_head_pair_eq_of_range 57541523968855453 40509232342592651263 1371287748987116736511 q 15
      near_head_bridge_3_21_len near_head_bridge_3_21_all hq

theorem near_head_pair_eq {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearMinimumCandidateList b c)
    (hq : q ∈ exactSecondChoicesAt2446 b c p) :
    computedHighRowsAtSecond b c p q = decodedHighRowsAtSecond b c p q := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact near_head_pair_eq_profile0 hp hq
  · exact near_head_pair_eq_profile1 hp hq
  · exact near_head_pair_eq_profile2 hp hq
  · exact near_head_pair_eq_profile3 hp hq

/-- Every admissible four-prime prefix whose binary weight with the close prime
is at least 108 appears in the certified table for its first prime. -/
theorem near_high_head_mem {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (hWeight : 108 ≤ nearHeadWeight c p q r s) : (p,q,r,s) ∈ nearHighHeadRows b c p := by
  apply near_high_head_mem_of_decoded (q := q)
  rw [← near_head_pair_eq hb hc (List.mem_toFinset.mp hp) (exact_second_mem hq)]
  unfold computedHighRowsAtSecond
  exact List.mem_flatMap.mpr ⟨r, (List.mem_insertionSort (· ≤ ·)).mpr (exact_third_mem hb hc hr),
    List.mem_map.mpr ⟨s, (List.mem_insertionSort (· ≤ ·)).mpr (List.mem_filter.mpr
      ⟨exact_fourth_mem hb hc hs, decide_eq_true hWeight⟩), rfl⟩⟩

#print axioms near_high_head_mem

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
