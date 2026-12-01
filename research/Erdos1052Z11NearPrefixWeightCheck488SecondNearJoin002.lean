import Erdos1052Z11NearPrefixWeightCheck488SecondNearJoin001
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0099
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0100
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0101
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0102
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0103
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0104
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0105
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0106
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0107
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0108
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0109
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0110
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0111
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0112
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0113
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0114
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0115
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0116
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0117
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0118
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0119
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0120
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0121
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0122
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0123
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0124
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0125
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0126
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0127
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0128
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0129
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0130
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0131
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0132
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0133
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0134
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0135
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0136
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0137
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0138
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0139
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0140
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0141
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0142
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0143
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0144
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0145
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0146
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0147
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0148
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0149

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00036_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00488_488,
      near_prefix_2_numeric_00489_488,
      near_prefix_2_numeric_00490_488,
      near_prefix_2_numeric_00491_488,
      near_prefix_2_numeric_00492_488,
      near_prefix_2_numeric_00493_488,
      near_prefix_2_numeric_00494_488,
      near_prefix_2_numeric_00495_488,
      near_prefix_2_numeric_00496_488,
      near_prefix_2_numeric_00497_488,
      near_prefix_2_numeric_00498_488,
      near_prefix_2_numeric_00499_488, trivial⟩

theorem near_prefix_2_join_00037_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00500_488,
      near_prefix_2_numeric_00501_488,
      near_prefix_2_numeric_00502_488,
      near_prefix_2_numeric_00503_488,
      near_prefix_2_numeric_00504_488,
      near_prefix_2_numeric_00505_488,
      near_prefix_2_numeric_00506_488,
      near_prefix_2_numeric_00507_488,
      near_prefix_2_numeric_00508_488,
      near_prefix_2_numeric_00509_488,
      near_prefix_2_numeric_00510_488,
      near_prefix_2_numeric_00511_488,
      near_prefix_2_numeric_00512_488,
      near_prefix_2_numeric_00513_488, trivial⟩

theorem near_prefix_2_join_00038_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 222800780807521697791 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00023_488,
      near_prefix_2_join_00024_488,
      near_prefix_2_join_00031_488,
      near_prefix_2_join_00032_488,
      near_prefix_2_join_00034_488,
      near_prefix_2_join_00035_488,
      near_prefix_2_join_00036_488,
      near_prefix_2_join_00037_488,
      near_prefix_2_numeric_00514_488,
      near_prefix_2_numeric_00515_488,
      near_prefix_2_numeric_00516_488,
      near_prefix_2_numeric_00517_488,
      near_prefix_2_numeric_00518_488,
      near_prefix_2_numeric_00519_488,
      near_prefix_2_numeric_00520_488,
      near_prefix_2_numeric_00521_488,
      near_prefix_2_numeric_00522_488,
      near_prefix_2_numeric_00523_488,
      near_prefix_2_numeric_00524_488,
      near_prefix_2_numeric_00525_488, trivial⟩

theorem near_prefix_2_join_00039_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00526_488,
      near_prefix_2_numeric_00527_488,
      near_prefix_2_numeric_00528_488,
      near_prefix_2_numeric_00529_488,
      near_prefix_2_numeric_00530_488,
      near_prefix_2_numeric_00531_488,
      near_prefix_2_numeric_00532_488,
      near_prefix_2_numeric_00533_488,
      near_prefix_2_numeric_00534_488,
      near_prefix_2_numeric_00535_488,
      near_prefix_2_numeric_00536_488,
      near_prefix_2_numeric_00537_488,
      near_prefix_2_numeric_00538_488,
      near_prefix_2_numeric_00539_488,
      near_prefix_2_numeric_00540_488,
      near_prefix_2_numeric_00541_488, trivial⟩

theorem near_prefix_2_join_00040_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00542_488,
      near_prefix_2_numeric_00543_488,
      near_prefix_2_numeric_00544_488,
      near_prefix_2_numeric_00545_488,
      near_prefix_2_numeric_00546_488,
      near_prefix_2_numeric_00547_488,
      near_prefix_2_numeric_00548_488,
      near_prefix_2_numeric_00549_488,
      near_prefix_2_numeric_00550_488,
      near_prefix_2_numeric_00551_488,
      near_prefix_2_numeric_00552_488,
      near_prefix_2_numeric_00553_488,
      near_prefix_2_numeric_00554_488,
      near_prefix_2_numeric_00555_488, trivial⟩

theorem near_prefix_2_join_00041_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = [648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00556_488,
      near_prefix_2_numeric_00557_488,
      near_prefix_2_numeric_00558_488,
      near_prefix_2_numeric_00559_488,
      near_prefix_2_numeric_00560_488,
      near_prefix_2_numeric_00561_488,
      near_prefix_2_numeric_00562_488,
      near_prefix_2_numeric_00563_488,
      near_prefix_2_numeric_00564_488,
      near_prefix_2_numeric_00565_488,
      near_prefix_2_numeric_00566_488,
      near_prefix_2_numeric_00567_488,
      near_prefix_2_numeric_00568_488, trivial⟩

theorem near_prefix_2_join_00042_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00569_488,
      near_prefix_2_numeric_00570_488,
      near_prefix_2_numeric_00571_488,
      near_prefix_2_numeric_00572_488,
      near_prefix_2_numeric_00573_488,
      near_prefix_2_numeric_00574_488,
      near_prefix_2_numeric_00575_488,
      near_prefix_2_numeric_00576_488,
      near_prefix_2_numeric_00577_488,
      near_prefix_2_numeric_00578_488,
      near_prefix_2_numeric_00579_488,
      near_prefix_2_numeric_00580_488,
      near_prefix_2_numeric_00581_488,
      near_prefix_2_numeric_00582_488,
      near_prefix_2_numeric_00583_488, trivial⟩

theorem near_prefix_2_join_00043_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00585_488,
      near_prefix_2_numeric_00586_488,
      near_prefix_2_numeric_00587_488,
      near_prefix_2_numeric_00588_488,
      near_prefix_2_numeric_00589_488,
      near_prefix_2_numeric_00590_488,
      near_prefix_2_numeric_00591_488,
      near_prefix_2_numeric_00592_488,
      near_prefix_2_numeric_00593_488,
      near_prefix_2_numeric_00594_488,
      near_prefix_2_numeric_00595_488,
      near_prefix_2_numeric_00596_488,
      near_prefix_2_numeric_00597_488,
      near_prefix_2_numeric_00598_488, trivial⟩

theorem near_prefix_2_join_00044_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 = [421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00040_488,
      near_prefix_2_join_00041_488,
      near_prefix_2_join_00042_488,
      near_prefix_2_numeric_00584_488,
      near_prefix_2_join_00043_488,
      near_prefix_2_numeric_00599_488,
      near_prefix_2_numeric_00600_488,
      near_prefix_2_numeric_00601_488,
      near_prefix_2_numeric_00602_488,
      near_prefix_2_numeric_00603_488,
      near_prefix_2_numeric_00604_488,
      near_prefix_2_numeric_00605_488,
      near_prefix_2_numeric_00606_488,
      near_prefix_2_numeric_00607_488,
      near_prefix_2_numeric_00608_488,
      near_prefix_2_numeric_00609_488,
      near_prefix_2_numeric_00610_488, trivial⟩

theorem near_prefix_2_join_00045_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00611_488,
      near_prefix_2_numeric_00612_488,
      near_prefix_2_numeric_00613_488,
      near_prefix_2_numeric_00614_488,
      near_prefix_2_numeric_00615_488,
      near_prefix_2_numeric_00616_488,
      near_prefix_2_numeric_00617_488,
      near_prefix_2_numeric_00618_488,
      near_prefix_2_numeric_00619_488,
      near_prefix_2_numeric_00620_488,
      near_prefix_2_numeric_00621_488,
      near_prefix_2_numeric_00622_488,
      near_prefix_2_numeric_00623_488,
      near_prefix_2_numeric_00624_488, trivial⟩

theorem near_prefix_2_join_00046_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00625_488,
      near_prefix_2_numeric_00626_488,
      near_prefix_2_numeric_00627_488,
      near_prefix_2_numeric_00628_488,
      near_prefix_2_numeric_00629_488,
      near_prefix_2_numeric_00630_488,
      near_prefix_2_numeric_00631_488,
      near_prefix_2_numeric_00632_488,
      near_prefix_2_numeric_00633_488,
      near_prefix_2_numeric_00634_488,
      near_prefix_2_numeric_00635_488, trivial⟩

theorem near_prefix_2_join_00047_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00636_488,
      near_prefix_2_numeric_00637_488,
      near_prefix_2_numeric_00638_488,
      near_prefix_2_numeric_00639_488,
      near_prefix_2_numeric_00640_488,
      near_prefix_2_numeric_00641_488,
      near_prefix_2_numeric_00642_488,
      near_prefix_2_numeric_00643_488,
      near_prefix_2_numeric_00644_488,
      near_prefix_2_numeric_00645_488,
      near_prefix_2_numeric_00646_488, trivial⟩

theorem near_prefix_2_join_00048_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 314422407899058274303 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 314422407899058274303 = [342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00039_488,
      near_prefix_2_join_00044_488,
      near_prefix_2_join_00045_488,
      near_prefix_2_join_00046_488,
      near_prefix_2_join_00047_488,
      near_prefix_2_numeric_00647_488,
      near_prefix_2_numeric_00648_488,
      near_prefix_2_numeric_00649_488,
      near_prefix_2_numeric_00650_488,
      near_prefix_2_numeric_00651_488,
      near_prefix_2_numeric_00652_488,
      near_prefix_2_numeric_00653_488,
      near_prefix_2_numeric_00654_488,
      near_prefix_2_numeric_00655_488,
      near_prefix_2_numeric_00656_488, trivial⟩

theorem near_prefix_2_join_00049_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 = [421232720687428272127, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00657_488,
      near_prefix_2_numeric_00658_488,
      near_prefix_2_numeric_00659_488,
      near_prefix_2_numeric_00660_488,
      near_prefix_2_numeric_00661_488,
      near_prefix_2_numeric_00662_488,
      near_prefix_2_numeric_00663_488,
      near_prefix_2_numeric_00664_488,
      near_prefix_2_numeric_00665_488,
      near_prefix_2_numeric_00666_488,
      near_prefix_2_numeric_00667_488,
      near_prefix_2_numeric_00668_488,
      near_prefix_2_numeric_00669_488,
      near_prefix_2_numeric_00670_488,
      near_prefix_2_numeric_00671_488,
      near_prefix_2_numeric_00672_488, trivial⟩

theorem near_prefix_2_join_00050_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 = [487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00673_488,
      near_prefix_2_numeric_00674_488,
      near_prefix_2_numeric_00675_488,
      near_prefix_2_numeric_00676_488,
      near_prefix_2_numeric_00677_488,
      near_prefix_2_numeric_00678_488,
      near_prefix_2_numeric_00679_488,
      near_prefix_2_numeric_00680_488,
      near_prefix_2_numeric_00681_488,
      near_prefix_2_numeric_00682_488,
      near_prefix_2_numeric_00683_488,
      near_prefix_2_numeric_00684_488,
      near_prefix_2_numeric_00685_488, trivial⟩

theorem near_prefix_2_join_00051_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 342821937246779184127 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00049_488,
      near_prefix_2_join_00050_488,
      near_prefix_2_numeric_00686_488,
      near_prefix_2_numeric_00687_488,
      near_prefix_2_numeric_00688_488,
      near_prefix_2_numeric_00689_488,
      near_prefix_2_numeric_00690_488,
      near_prefix_2_numeric_00691_488,
      near_prefix_2_numeric_00692_488,
      near_prefix_2_numeric_00693_488,
      near_prefix_2_numeric_00694_488,
      near_prefix_2_numeric_00695_488,
      near_prefix_2_numeric_00696_488,
      near_prefix_2_numeric_00697_488, trivial⟩

theorem near_prefix_2_join_00052_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00698_488,
      near_prefix_2_numeric_00699_488,
      near_prefix_2_numeric_00700_488,
      near_prefix_2_numeric_00701_488,
      near_prefix_2_numeric_00702_488,
      near_prefix_2_numeric_00703_488,
      near_prefix_2_numeric_00704_488,
      near_prefix_2_numeric_00705_488,
      near_prefix_2_numeric_00706_488,
      near_prefix_2_numeric_00707_488,
      near_prefix_2_numeric_00708_488,
      near_prefix_2_numeric_00709_488,
      near_prefix_2_numeric_00710_488,
      near_prefix_2_numeric_00711_488, trivial⟩

theorem near_prefix_2_join_00053_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00052_488,
      near_prefix_2_numeric_00712_488,
      near_prefix_2_numeric_00713_488,
      near_prefix_2_numeric_00714_488,
      near_prefix_2_numeric_00715_488,
      near_prefix_2_numeric_00716_488,
      near_prefix_2_numeric_00717_488,
      near_prefix_2_numeric_00718_488,
      near_prefix_2_numeric_00719_488,
      near_prefix_2_numeric_00720_488,
      near_prefix_2_numeric_00721_488,
      near_prefix_2_numeric_00722_488,
      near_prefix_2_numeric_00723_488,
      near_prefix_2_numeric_00724_488,
      near_prefix_2_numeric_00725_488, trivial⟩

#print axioms near_prefix_2_join_00053_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
