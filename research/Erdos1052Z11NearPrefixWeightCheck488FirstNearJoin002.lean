import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin001
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0091
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0103
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0104
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0105
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0106
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0107
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0108
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0109
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0110
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0111
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0112
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0113
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0114
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0115
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0116
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0117
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0118
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0119
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0120
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0121
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0122
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0123
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0124
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0125
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0126
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0127
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0128
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0129
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0130
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0131
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0132
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0133
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0134
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0135
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0136
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0137
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0138
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0139
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0140
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0141
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0142
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0143
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0144
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0145
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0146
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0147
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0148
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0149
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0150
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0151
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0152
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0153
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0154
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0155
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0156

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00036_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 = [935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00530_488,
      near_prefix_0_numeric_00531_488,
      near_prefix_0_numeric_00532_488,
      near_prefix_0_numeric_00533_488,
      near_prefix_0_numeric_00534_488,
      near_prefix_0_numeric_00535_488,
      near_prefix_0_numeric_00536_488,
      near_prefix_0_numeric_00537_488,
      near_prefix_0_numeric_00538_488,
      near_prefix_0_numeric_00539_488,
      near_prefix_0_numeric_00540_488,
      near_prefix_0_numeric_00541_488,
      near_prefix_0_numeric_00542_488,
      near_prefix_0_numeric_00543_488, trivial⟩

theorem near_prefix_0_join_00037_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 = [942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00544_488,
      near_prefix_0_numeric_00545_488,
      near_prefix_0_numeric_00546_488,
      near_prefix_0_numeric_00547_488,
      near_prefix_0_numeric_00548_488,
      near_prefix_0_numeric_00549_488,
      near_prefix_0_numeric_00550_488,
      near_prefix_0_numeric_00551_488,
      near_prefix_0_numeric_00552_488,
      near_prefix_0_numeric_00553_488,
      near_prefix_0_numeric_00554_488,
      near_prefix_0_numeric_00555_488,
      near_prefix_0_numeric_00556_488,
      near_prefix_0_numeric_00557_488, trivial⟩

theorem near_prefix_0_join_00038_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00031_488,
      near_prefix_0_numeric_00470_488,
      near_prefix_0_join_00032_488,
      near_prefix_0_join_00033_488,
      near_prefix_0_join_00034_488,
      near_prefix_0_join_00035_488,
      near_prefix_0_join_00036_488,
      near_prefix_0_join_00037_488,
      near_prefix_0_numeric_00558_488,
      near_prefix_0_numeric_00559_488,
      near_prefix_0_numeric_00560_488,
      near_prefix_0_numeric_00561_488,
      near_prefix_0_numeric_00562_488,
      near_prefix_0_numeric_00563_488,
      near_prefix_0_numeric_00564_488,
      near_prefix_0_numeric_00565_488,
      near_prefix_0_numeric_00566_488,
      near_prefix_0_numeric_00567_488,
      near_prefix_0_numeric_00568_488,
      near_prefix_0_numeric_00569_488,
      near_prefix_0_numeric_00570_488,
      near_prefix_0_numeric_00571_488, trivial⟩

theorem near_prefix_0_join_00039_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00572_488,
      near_prefix_0_numeric_00573_488,
      near_prefix_0_numeric_00574_488,
      near_prefix_0_numeric_00575_488,
      near_prefix_0_numeric_00576_488,
      near_prefix_0_numeric_00577_488,
      near_prefix_0_numeric_00578_488,
      near_prefix_0_numeric_00579_488,
      near_prefix_0_numeric_00580_488,
      near_prefix_0_numeric_00581_488,
      near_prefix_0_numeric_00582_488,
      near_prefix_0_numeric_00583_488,
      near_prefix_0_numeric_00584_488,
      near_prefix_0_numeric_00585_488,
      near_prefix_0_numeric_00586_488,
      near_prefix_0_numeric_00587_488,
      near_prefix_0_numeric_00588_488,
      near_prefix_0_numeric_00589_488,
      near_prefix_0_numeric_00590_488, trivial⟩

theorem near_prefix_0_join_00040_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 = [842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00594_488,
      near_prefix_0_numeric_00595_488,
      near_prefix_0_numeric_00596_488,
      near_prefix_0_numeric_00597_488,
      near_prefix_0_numeric_00598_488,
      near_prefix_0_numeric_00599_488,
      near_prefix_0_numeric_00600_488,
      near_prefix_0_numeric_00601_488,
      near_prefix_0_numeric_00602_488,
      near_prefix_0_numeric_00603_488,
      near_prefix_0_numeric_00604_488,
      near_prefix_0_numeric_00605_488,
      near_prefix_0_numeric_00606_488,
      near_prefix_0_numeric_00607_488,
      near_prefix_0_numeric_00608_488, trivial⟩

theorem near_prefix_0_join_00041_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00591_488,
      near_prefix_0_numeric_00592_488,
      near_prefix_0_numeric_00593_488,
      near_prefix_0_join_00040_488,
      near_prefix_0_numeric_00609_488,
      near_prefix_0_numeric_00610_488,
      near_prefix_0_numeric_00611_488,
      near_prefix_0_numeric_00612_488,
      near_prefix_0_numeric_00613_488,
      near_prefix_0_numeric_00614_488,
      near_prefix_0_numeric_00615_488,
      near_prefix_0_numeric_00616_488,
      near_prefix_0_numeric_00617_488,
      near_prefix_0_numeric_00618_488,
      near_prefix_0_numeric_00619_488,
      near_prefix_0_numeric_00620_488,
      near_prefix_0_numeric_00621_488, trivial⟩

theorem near_prefix_0_join_00042_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00622_488,
      near_prefix_0_numeric_00623_488,
      near_prefix_0_numeric_00624_488,
      near_prefix_0_numeric_00625_488,
      near_prefix_0_numeric_00626_488,
      near_prefix_0_numeric_00627_488,
      near_prefix_0_numeric_00628_488,
      near_prefix_0_numeric_00629_488,
      near_prefix_0_numeric_00630_488,
      near_prefix_0_numeric_00631_488,
      near_prefix_0_numeric_00632_488,
      near_prefix_0_numeric_00633_488,
      near_prefix_0_numeric_00634_488,
      near_prefix_0_numeric_00635_488,
      near_prefix_0_numeric_00636_488,
      near_prefix_0_numeric_00637_488, trivial⟩

theorem near_prefix_0_join_00043_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00638_488,
      near_prefix_0_numeric_00639_488,
      near_prefix_0_numeric_00640_488,
      near_prefix_0_numeric_00641_488,
      near_prefix_0_numeric_00642_488,
      near_prefix_0_numeric_00643_488,
      near_prefix_0_numeric_00644_488,
      near_prefix_0_numeric_00645_488,
      near_prefix_0_numeric_00646_488,
      near_prefix_0_numeric_00647_488,
      near_prefix_0_numeric_00648_488,
      near_prefix_0_numeric_00649_488,
      near_prefix_0_numeric_00650_488,
      near_prefix_0_numeric_00651_488,
      near_prefix_0_numeric_00652_488,
      near_prefix_0_numeric_00653_488, trivial⟩

theorem near_prefix_0_join_00044_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00654_488,
      near_prefix_0_numeric_00655_488,
      near_prefix_0_numeric_00656_488,
      near_prefix_0_numeric_00657_488,
      near_prefix_0_numeric_00658_488,
      near_prefix_0_numeric_00659_488,
      near_prefix_0_numeric_00660_488,
      near_prefix_0_numeric_00661_488,
      near_prefix_0_numeric_00662_488,
      near_prefix_0_numeric_00663_488,
      near_prefix_0_numeric_00664_488,
      near_prefix_0_numeric_00665_488,
      near_prefix_0_numeric_00666_488,
      near_prefix_0_numeric_00667_488, trivial⟩

theorem near_prefix_0_join_00045_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00668_488,
      near_prefix_0_numeric_00669_488,
      near_prefix_0_numeric_00670_488,
      near_prefix_0_numeric_00671_488,
      near_prefix_0_numeric_00672_488,
      near_prefix_0_numeric_00673_488,
      near_prefix_0_numeric_00674_488,
      near_prefix_0_numeric_00675_488,
      near_prefix_0_numeric_00676_488,
      near_prefix_0_numeric_00677_488,
      near_prefix_0_numeric_00678_488,
      near_prefix_0_numeric_00679_488,
      near_prefix_0_numeric_00680_488,
      near_prefix_0_numeric_00681_488,
      near_prefix_0_numeric_00682_488, trivial⟩

theorem near_prefix_0_join_00046_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 222800780807521697791 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00028_488,
      near_prefix_0_join_00030_488,
      near_prefix_0_join_00038_488,
      near_prefix_0_join_00039_488,
      near_prefix_0_join_00041_488,
      near_prefix_0_join_00042_488,
      near_prefix_0_join_00043_488,
      near_prefix_0_join_00044_488,
      near_prefix_0_join_00045_488,
      near_prefix_0_numeric_00683_488,
      near_prefix_0_numeric_00684_488,
      near_prefix_0_numeric_00685_488,
      near_prefix_0_numeric_00686_488,
      near_prefix_0_numeric_00687_488,
      near_prefix_0_numeric_00688_488,
      near_prefix_0_numeric_00689_488,
      near_prefix_0_numeric_00690_488,
      near_prefix_0_numeric_00691_488,
      near_prefix_0_numeric_00692_488,
      near_prefix_0_numeric_00693_488,
      near_prefix_0_numeric_00694_488, trivial⟩

theorem near_prefix_0_join_00047_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00695_488,
      near_prefix_0_numeric_00696_488,
      near_prefix_0_numeric_00697_488,
      near_prefix_0_numeric_00698_488,
      near_prefix_0_numeric_00699_488,
      near_prefix_0_numeric_00700_488,
      near_prefix_0_numeric_00701_488,
      near_prefix_0_numeric_00702_488,
      near_prefix_0_numeric_00703_488,
      near_prefix_0_numeric_00704_488,
      near_prefix_0_numeric_00705_488,
      near_prefix_0_numeric_00706_488,
      near_prefix_0_numeric_00707_488,
      near_prefix_0_numeric_00708_488,
      near_prefix_0_numeric_00709_488,
      near_prefix_0_numeric_00710_488,
      near_prefix_0_numeric_00711_488,
      near_prefix_0_numeric_00712_488, trivial⟩

theorem near_prefix_0_join_00048_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00713_488,
      near_prefix_0_numeric_00714_488,
      near_prefix_0_numeric_00715_488,
      near_prefix_0_numeric_00716_488,
      near_prefix_0_numeric_00717_488,
      near_prefix_0_numeric_00718_488,
      near_prefix_0_numeric_00719_488,
      near_prefix_0_numeric_00720_488,
      near_prefix_0_numeric_00721_488,
      near_prefix_0_numeric_00722_488,
      near_prefix_0_numeric_00723_488,
      near_prefix_0_numeric_00724_488,
      near_prefix_0_numeric_00725_488,
      near_prefix_0_numeric_00726_488,
      near_prefix_0_numeric_00727_488, trivial⟩

theorem near_prefix_0_join_00049_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = [648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00728_488,
      near_prefix_0_numeric_00729_488,
      near_prefix_0_numeric_00730_488,
      near_prefix_0_numeric_00731_488,
      near_prefix_0_numeric_00732_488,
      near_prefix_0_numeric_00733_488,
      near_prefix_0_numeric_00734_488,
      near_prefix_0_numeric_00735_488,
      near_prefix_0_numeric_00736_488,
      near_prefix_0_numeric_00737_488,
      near_prefix_0_numeric_00738_488,
      near_prefix_0_numeric_00739_488,
      near_prefix_0_numeric_00740_488,
      near_prefix_0_numeric_00741_488, trivial⟩

theorem near_prefix_0_join_00050_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 = [648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00742_488,
      near_prefix_0_numeric_00743_488,
      near_prefix_0_numeric_00744_488,
      near_prefix_0_numeric_00745_488,
      near_prefix_0_numeric_00746_488,
      near_prefix_0_numeric_00747_488,
      near_prefix_0_numeric_00748_488,
      near_prefix_0_numeric_00749_488,
      near_prefix_0_numeric_00750_488,
      near_prefix_0_numeric_00751_488,
      near_prefix_0_numeric_00752_488,
      near_prefix_0_numeric_00753_488,
      near_prefix_0_numeric_00754_488,
      near_prefix_0_numeric_00755_488, trivial⟩

theorem near_prefix_0_join_00051_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00756_488,
      near_prefix_0_numeric_00757_488,
      near_prefix_0_numeric_00758_488,
      near_prefix_0_numeric_00759_488,
      near_prefix_0_numeric_00760_488,
      near_prefix_0_numeric_00761_488,
      near_prefix_0_numeric_00762_488,
      near_prefix_0_numeric_00763_488,
      near_prefix_0_numeric_00764_488,
      near_prefix_0_numeric_00765_488,
      near_prefix_0_numeric_00766_488,
      near_prefix_0_numeric_00767_488,
      near_prefix_0_numeric_00768_488,
      near_prefix_0_numeric_00769_488,
      near_prefix_0_numeric_00770_488,
      near_prefix_0_numeric_00771_488, trivial⟩

theorem near_prefix_0_join_00052_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00773_488,
      near_prefix_0_numeric_00774_488,
      near_prefix_0_numeric_00775_488,
      near_prefix_0_numeric_00776_488,
      near_prefix_0_numeric_00777_488,
      near_prefix_0_numeric_00778_488,
      near_prefix_0_numeric_00779_488,
      near_prefix_0_numeric_00780_488,
      near_prefix_0_numeric_00781_488,
      near_prefix_0_numeric_00782_488,
      near_prefix_0_numeric_00783_488,
      near_prefix_0_numeric_00784_488,
      near_prefix_0_numeric_00785_488,
      near_prefix_0_numeric_00786_488,
      near_prefix_0_numeric_00787_488, trivial⟩

theorem near_prefix_0_join_00053_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 = [421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00048_488,
      near_prefix_0_join_00049_488,
      near_prefix_0_join_00050_488,
      near_prefix_0_join_00051_488,
      near_prefix_0_numeric_00772_488,
      near_prefix_0_join_00052_488,
      near_prefix_0_numeric_00788_488,
      near_prefix_0_numeric_00789_488,
      near_prefix_0_numeric_00790_488,
      near_prefix_0_numeric_00791_488,
      near_prefix_0_numeric_00792_488,
      near_prefix_0_numeric_00793_488,
      near_prefix_0_numeric_00794_488,
      near_prefix_0_numeric_00795_488,
      near_prefix_0_numeric_00796_488,
      near_prefix_0_numeric_00797_488,
      near_prefix_0_numeric_00798_488,
      near_prefix_0_numeric_00799_488,
      near_prefix_0_numeric_00800_488, trivial⟩

#print axioms near_prefix_0_join_00053_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
