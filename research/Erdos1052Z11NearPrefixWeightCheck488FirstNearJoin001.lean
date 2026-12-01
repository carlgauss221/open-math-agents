import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin000
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0047
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0048
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0049
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0050
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0051
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0052
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0053
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0054
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0055
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0056
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0057
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0058
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0059
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0060
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0061
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0062
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0063
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0064
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0065
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0066
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0067
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0068
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0069
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0070
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0071
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0072
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0073
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0074
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0075
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0076
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0077
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0078
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0079
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0080
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0081
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0082
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0083
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0084
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0085
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0086
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0087
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0088
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0089
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0090
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0092
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0093
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0094
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0095
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0096
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0097
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0098
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0099
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0100
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0101
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0102
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0103

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00018_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 = [87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 264999785091355018394623, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 456295952696918576534533, 540157559966330609481727, 560660694985880372854783, 658515961526949865406407] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00240_488,
      near_prefix_0_numeric_00241_488,
      near_prefix_0_numeric_00242_488,
      near_prefix_0_numeric_00243_488,
      near_prefix_0_numeric_00244_488,
      near_prefix_0_numeric_00245_488,
      near_prefix_0_numeric_00246_488,
      near_prefix_0_numeric_00247_488,
      near_prefix_0_numeric_00248_488,
      near_prefix_0_numeric_00249_488,
      near_prefix_0_numeric_00250_488,
      near_prefix_0_numeric_00251_488,
      near_prefix_0_numeric_00252_488,
      near_prefix_0_numeric_00253_488,
      near_prefix_0_numeric_00254_488,
      near_prefix_0_numeric_00255_488,
      near_prefix_0_numeric_00256_488, trivial⟩

theorem near_prefix_0_join_00019_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00258_488,
      near_prefix_0_numeric_00259_488,
      near_prefix_0_numeric_00260_488,
      near_prefix_0_numeric_00261_488,
      near_prefix_0_numeric_00262_488,
      near_prefix_0_numeric_00263_488,
      near_prefix_0_numeric_00264_488,
      near_prefix_0_numeric_00265_488,
      near_prefix_0_numeric_00266_488,
      near_prefix_0_numeric_00267_488,
      near_prefix_0_numeric_00268_488,
      near_prefix_0_numeric_00269_488,
      near_prefix_0_numeric_00270_488,
      near_prefix_0_numeric_00271_488, trivial⟩

theorem near_prefix_0_join_00020_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00018_488,
      near_prefix_0_numeric_00257_488,
      near_prefix_0_join_00019_488,
      near_prefix_0_numeric_00272_488,
      near_prefix_0_numeric_00273_488,
      near_prefix_0_numeric_00274_488,
      near_prefix_0_numeric_00275_488,
      near_prefix_0_numeric_00276_488,
      near_prefix_0_numeric_00277_488,
      near_prefix_0_numeric_00278_488,
      near_prefix_0_numeric_00279_488,
      near_prefix_0_numeric_00280_488,
      near_prefix_0_numeric_00281_488,
      near_prefix_0_numeric_00282_488,
      near_prefix_0_numeric_00283_488,
      near_prefix_0_numeric_00284_488,
      near_prefix_0_numeric_00285_488,
      near_prefix_0_numeric_00286_488,
      near_prefix_0_numeric_00287_488, trivial⟩

theorem near_prefix_0_join_00021_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00288_488,
      near_prefix_0_numeric_00289_488,
      near_prefix_0_numeric_00290_488,
      near_prefix_0_numeric_00291_488,
      near_prefix_0_numeric_00292_488,
      near_prefix_0_numeric_00293_488,
      near_prefix_0_numeric_00294_488,
      near_prefix_0_numeric_00295_488,
      near_prefix_0_numeric_00296_488,
      near_prefix_0_numeric_00297_488,
      near_prefix_0_numeric_00298_488,
      near_prefix_0_numeric_00299_488,
      near_prefix_0_numeric_00300_488,
      near_prefix_0_numeric_00301_488,
      near_prefix_0_numeric_00302_488,
      near_prefix_0_numeric_00303_488,
      near_prefix_0_numeric_00304_488, trivial⟩

theorem near_prefix_0_join_00022_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00305_488,
      near_prefix_0_numeric_00306_488,
      near_prefix_0_numeric_00307_488,
      near_prefix_0_numeric_00308_488,
      near_prefix_0_numeric_00309_488,
      near_prefix_0_numeric_00310_488,
      near_prefix_0_numeric_00311_488,
      near_prefix_0_numeric_00312_488,
      near_prefix_0_numeric_00313_488,
      near_prefix_0_numeric_00314_488,
      near_prefix_0_numeric_00315_488,
      near_prefix_0_numeric_00316_488,
      near_prefix_0_numeric_00317_488,
      near_prefix_0_numeric_00318_488,
      near_prefix_0_numeric_00319_488,
      near_prefix_0_numeric_00320_488,
      near_prefix_0_numeric_00321_488, trivial⟩

theorem near_prefix_0_join_00023_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 = [574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00322_488,
      near_prefix_0_numeric_00323_488,
      near_prefix_0_numeric_00324_488,
      near_prefix_0_numeric_00325_488,
      near_prefix_0_numeric_00326_488,
      near_prefix_0_numeric_00327_488,
      near_prefix_0_numeric_00328_488,
      near_prefix_0_numeric_00329_488,
      near_prefix_0_numeric_00330_488,
      near_prefix_0_numeric_00331_488,
      near_prefix_0_numeric_00332_488,
      near_prefix_0_numeric_00333_488,
      near_prefix_0_numeric_00334_488,
      near_prefix_0_numeric_00335_488,
      near_prefix_0_numeric_00336_488,
      near_prefix_0_numeric_00337_488,
      near_prefix_0_numeric_00338_488, trivial⟩

theorem near_prefix_0_join_00024_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00339_488,
      near_prefix_0_numeric_00340_488,
      near_prefix_0_numeric_00341_488,
      near_prefix_0_numeric_00342_488,
      near_prefix_0_numeric_00343_488,
      near_prefix_0_numeric_00344_488,
      near_prefix_0_numeric_00345_488,
      near_prefix_0_numeric_00346_488,
      near_prefix_0_numeric_00347_488,
      near_prefix_0_numeric_00348_488,
      near_prefix_0_numeric_00349_488,
      near_prefix_0_numeric_00350_488,
      near_prefix_0_numeric_00351_488,
      near_prefix_0_numeric_00352_488,
      near_prefix_0_numeric_00353_488,
      near_prefix_0_numeric_00354_488,
      near_prefix_0_numeric_00355_488,
      near_prefix_0_numeric_00356_488, trivial⟩

theorem near_prefix_0_join_00025_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00358_488,
      near_prefix_0_numeric_00359_488,
      near_prefix_0_numeric_00360_488,
      near_prefix_0_numeric_00361_488,
      near_prefix_0_numeric_00362_488,
      near_prefix_0_numeric_00363_488,
      near_prefix_0_numeric_00364_488,
      near_prefix_0_numeric_00365_488,
      near_prefix_0_numeric_00366_488,
      near_prefix_0_numeric_00367_488,
      near_prefix_0_numeric_00368_488,
      near_prefix_0_numeric_00369_488,
      near_prefix_0_numeric_00370_488,
      near_prefix_0_numeric_00371_488,
      near_prefix_0_numeric_00372_488,
      near_prefix_0_numeric_00373_488,
      near_prefix_0_numeric_00374_488, trivial⟩

theorem near_prefix_0_join_00026_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 177917354031751407391 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 177917354031751407391 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00016_488,
      near_prefix_0_join_00017_488,
      near_prefix_0_join_00020_488,
      near_prefix_0_join_00021_488,
      near_prefix_0_join_00022_488,
      near_prefix_0_join_00023_488,
      near_prefix_0_join_00024_488,
      near_prefix_0_numeric_00357_488,
      near_prefix_0_join_00025_488,
      near_prefix_0_numeric_00375_488,
      near_prefix_0_numeric_00376_488,
      near_prefix_0_numeric_00377_488,
      near_prefix_0_numeric_00378_488,
      near_prefix_0_numeric_00379_488,
      near_prefix_0_numeric_00380_488,
      near_prefix_0_numeric_00381_488,
      near_prefix_0_numeric_00382_488,
      near_prefix_0_numeric_00383_488,
      near_prefix_0_numeric_00384_488,
      near_prefix_0_numeric_00385_488,
      near_prefix_0_numeric_00386_488,
      near_prefix_0_numeric_00387_488,
      near_prefix_0_numeric_00388_488,
      near_prefix_0_numeric_00389_488, trivial⟩

theorem near_prefix_0_join_00027_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 = [4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00391_488,
      near_prefix_0_numeric_00392_488,
      near_prefix_0_numeric_00393_488,
      near_prefix_0_numeric_00394_488,
      near_prefix_0_numeric_00395_488,
      near_prefix_0_numeric_00396_488,
      near_prefix_0_numeric_00397_488,
      near_prefix_0_numeric_00398_488,
      near_prefix_0_numeric_00399_488,
      near_prefix_0_numeric_00400_488,
      near_prefix_0_numeric_00401_488,
      near_prefix_0_numeric_00402_488,
      near_prefix_0_numeric_00403_488,
      near_prefix_0_numeric_00404_488,
      near_prefix_0_numeric_00405_488,
      near_prefix_0_numeric_00406_488, trivial⟩

theorem near_prefix_0_join_00028_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00390_488,
      near_prefix_0_join_00027_488,
      near_prefix_0_numeric_00407_488,
      near_prefix_0_numeric_00408_488,
      near_prefix_0_numeric_00409_488,
      near_prefix_0_numeric_00410_488,
      near_prefix_0_numeric_00411_488,
      near_prefix_0_numeric_00412_488,
      near_prefix_0_numeric_00413_488,
      near_prefix_0_numeric_00414_488,
      near_prefix_0_numeric_00415_488,
      near_prefix_0_numeric_00416_488,
      near_prefix_0_numeric_00417_488,
      near_prefix_0_numeric_00418_488,
      near_prefix_0_numeric_00419_488,
      near_prefix_0_numeric_00420_488,
      near_prefix_0_numeric_00421_488, trivial⟩

theorem near_prefix_0_join_00029_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 = [60336654983836014215167, 60336660955433136406351, 87762156118087246450687, 87762416054060474957647, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 114073999773451109268991, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 264999785091355018394623, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 540157559966330609481727] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00422_488,
      near_prefix_0_numeric_00423_488,
      near_prefix_0_numeric_00424_488,
      near_prefix_0_numeric_00425_488,
      near_prefix_0_numeric_00426_488,
      near_prefix_0_numeric_00427_488,
      near_prefix_0_numeric_00428_488,
      near_prefix_0_numeric_00429_488,
      near_prefix_0_numeric_00430_488,
      near_prefix_0_numeric_00431_488,
      near_prefix_0_numeric_00432_488,
      near_prefix_0_numeric_00433_488,
      near_prefix_0_numeric_00434_488,
      near_prefix_0_numeric_00435_488,
      near_prefix_0_numeric_00436_488,
      near_prefix_0_numeric_00437_488,
      near_prefix_0_numeric_00438_488,
      near_prefix_0_numeric_00439_488, trivial⟩

theorem near_prefix_0_join_00030_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 = [498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00029_488,
      near_prefix_0_numeric_00440_488,
      near_prefix_0_numeric_00441_488,
      near_prefix_0_numeric_00442_488,
      near_prefix_0_numeric_00443_488,
      near_prefix_0_numeric_00444_488,
      near_prefix_0_numeric_00445_488,
      near_prefix_0_numeric_00446_488,
      near_prefix_0_numeric_00447_488,
      near_prefix_0_numeric_00448_488,
      near_prefix_0_numeric_00449_488,
      near_prefix_0_numeric_00450_488,
      near_prefix_0_numeric_00451_488,
      near_prefix_0_numeric_00452_488,
      near_prefix_0_numeric_00453_488,
      near_prefix_0_numeric_00454_488,
      near_prefix_0_numeric_00455_488,
      near_prefix_0_numeric_00456_488,
      near_prefix_0_numeric_00457_488, trivial⟩

theorem near_prefix_0_join_00031_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 = [4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 30168330516741023596543] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00458_488,
      near_prefix_0_numeric_00459_488,
      near_prefix_0_numeric_00460_488,
      near_prefix_0_numeric_00461_488,
      near_prefix_0_numeric_00462_488,
      near_prefix_0_numeric_00463_488,
      near_prefix_0_numeric_00464_488,
      near_prefix_0_numeric_00465_488,
      near_prefix_0_numeric_00466_488,
      near_prefix_0_numeric_00467_488,
      near_prefix_0_numeric_00468_488,
      near_prefix_0_numeric_00469_488, trivial⟩

theorem near_prefix_0_join_00032_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 = [2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00471_488,
      near_prefix_0_numeric_00472_488,
      near_prefix_0_numeric_00473_488,
      near_prefix_0_numeric_00474_488,
      near_prefix_0_numeric_00475_488,
      near_prefix_0_numeric_00476_488,
      near_prefix_0_numeric_00477_488,
      near_prefix_0_numeric_00478_488,
      near_prefix_0_numeric_00479_488,
      near_prefix_0_numeric_00480_488,
      near_prefix_0_numeric_00481_488,
      near_prefix_0_numeric_00482_488,
      near_prefix_0_numeric_00483_488, trivial⟩

theorem near_prefix_0_join_00033_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 = [1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00484_488,
      near_prefix_0_numeric_00485_488,
      near_prefix_0_numeric_00486_488,
      near_prefix_0_numeric_00487_488,
      near_prefix_0_numeric_00488_488,
      near_prefix_0_numeric_00489_488,
      near_prefix_0_numeric_00490_488,
      near_prefix_0_numeric_00491_488,
      near_prefix_0_numeric_00492_488,
      near_prefix_0_numeric_00493_488,
      near_prefix_0_numeric_00494_488, trivial⟩

theorem near_prefix_0_join_00034_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 = [1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00495_488,
      near_prefix_0_numeric_00496_488,
      near_prefix_0_numeric_00497_488,
      near_prefix_0_numeric_00498_488,
      near_prefix_0_numeric_00499_488,
      near_prefix_0_numeric_00500_488,
      near_prefix_0_numeric_00501_488,
      near_prefix_0_numeric_00502_488,
      near_prefix_0_numeric_00503_488,
      near_prefix_0_numeric_00504_488,
      near_prefix_0_numeric_00505_488,
      near_prefix_0_numeric_00506_488,
      near_prefix_0_numeric_00507_488,
      near_prefix_0_numeric_00508_488,
      near_prefix_0_numeric_00509_488,
      near_prefix_0_numeric_00510_488,
      near_prefix_0_numeric_00511_488,
      near_prefix_0_numeric_00512_488, trivial⟩

theorem near_prefix_0_join_00035_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 = [921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00513_488,
      near_prefix_0_numeric_00514_488,
      near_prefix_0_numeric_00515_488,
      near_prefix_0_numeric_00516_488,
      near_prefix_0_numeric_00517_488,
      near_prefix_0_numeric_00518_488,
      near_prefix_0_numeric_00519_488,
      near_prefix_0_numeric_00520_488,
      near_prefix_0_numeric_00521_488,
      near_prefix_0_numeric_00522_488,
      near_prefix_0_numeric_00523_488,
      near_prefix_0_numeric_00524_488,
      near_prefix_0_numeric_00525_488,
      near_prefix_0_numeric_00526_488,
      near_prefix_0_numeric_00527_488,
      near_prefix_0_numeric_00528_488,
      near_prefix_0_numeric_00529_488, trivial⟩

#print axioms near_prefix_0_join_00035_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
