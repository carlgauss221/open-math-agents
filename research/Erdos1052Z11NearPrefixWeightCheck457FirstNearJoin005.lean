import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin001
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin002
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin003
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin004
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0073
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0074
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0075
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0076
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0077
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0078
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0079
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0080
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0081
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0082
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0083
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0084

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00025_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 17520646718308761651703, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842632128360292351, 52312028114205820387327] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00424_457,
      near_prefix_0_numeric_00425_457,
      near_prefix_0_numeric_00426_457,
      near_prefix_0_numeric_00427_457,
      near_prefix_0_numeric_00428_457,
      near_prefix_0_numeric_00429_457,
      near_prefix_0_numeric_00430_457,
      near_prefix_0_numeric_00431_457,
      near_prefix_0_numeric_00432_457,
      near_prefix_0_numeric_00433_457,
      near_prefix_0_numeric_00434_457,
      near_prefix_0_numeric_00435_457, trivial⟩

theorem near_prefix_0_join_00026_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 = [2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4633559988187553595391, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 17383762203182467708417, 17520646718308761651703, 18505519322966204489971, 19606468684492554823507] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00423_457,
      near_prefix_0_join_00025_457,
      near_prefix_0_numeric_00436_457,
      near_prefix_0_numeric_00437_457,
      near_prefix_0_numeric_00438_457,
      near_prefix_0_numeric_00439_457,
      near_prefix_0_numeric_00440_457,
      near_prefix_0_numeric_00441_457,
      near_prefix_0_numeric_00442_457,
      near_prefix_0_numeric_00443_457,
      near_prefix_0_numeric_00444_457,
      near_prefix_0_numeric_00445_457,
      near_prefix_0_numeric_00446_457, trivial⟩

theorem near_prefix_0_join_00027_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 = [2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00447_457,
      near_prefix_0_numeric_00448_457,
      near_prefix_0_numeric_00449_457,
      near_prefix_0_numeric_00450_457,
      near_prefix_0_numeric_00451_457,
      near_prefix_0_numeric_00452_457,
      near_prefix_0_numeric_00453_457,
      near_prefix_0_numeric_00454_457,
      near_prefix_0_numeric_00455_457,
      near_prefix_0_numeric_00456_457,
      near_prefix_0_numeric_00457_457,
      near_prefix_0_numeric_00458_457, trivial⟩

theorem near_prefix_0_join_00028_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 = [3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00459_457,
      near_prefix_0_numeric_00460_457,
      near_prefix_0_numeric_00461_457,
      near_prefix_0_numeric_00462_457,
      near_prefix_0_numeric_00463_457,
      near_prefix_0_numeric_00464_457,
      near_prefix_0_numeric_00465_457,
      near_prefix_0_numeric_00466_457,
      near_prefix_0_numeric_00467_457,
      near_prefix_0_numeric_00468_457, trivial⟩

theorem near_prefix_0_join_00029_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 117845041088275939327 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 117845041088275939327 = [1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00007_457,
      near_prefix_0_join_00008_457,
      near_prefix_0_join_00010_457,
      near_prefix_0_join_00011_457,
      near_prefix_0_join_00016_457,
      near_prefix_0_join_00019_457,
      near_prefix_0_join_00024_457,
      near_prefix_0_join_00026_457,
      near_prefix_0_join_00027_457,
      near_prefix_0_join_00028_457,
      near_prefix_0_numeric_00469_457,
      near_prefix_0_numeric_00470_457,
      near_prefix_0_numeric_00471_457,
      near_prefix_0_numeric_00472_457,
      near_prefix_0_numeric_00473_457,
      near_prefix_0_numeric_00474_457,
      near_prefix_0_numeric_00475_457,
      near_prefix_0_numeric_00476_457,
      near_prefix_0_numeric_00477_457, trivial⟩

#print axioms near_prefix_0_join_00029_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
