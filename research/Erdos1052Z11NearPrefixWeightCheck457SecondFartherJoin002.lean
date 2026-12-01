import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0022
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0023
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0024
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0025
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0026
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0027
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0028
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0029
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0030
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0031
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0032
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0033
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0034
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0035
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0036
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0037
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0038
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0039

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00010_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 6586324892829310687651, 7542082625862726303871] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00132_457,
      near_prefix_3_numeric_00133_457,
      near_prefix_3_numeric_00134_457,
      near_prefix_3_numeric_00135_457,
      near_prefix_3_numeric_00136_457,
      near_prefix_3_numeric_00137_457,
      near_prefix_3_numeric_00138_457,
      near_prefix_3_numeric_00139_457,
      near_prefix_3_numeric_00140_457,
      near_prefix_3_numeric_00141_457,
      near_prefix_3_numeric_00142_457,
      near_prefix_3_numeric_00143_457,
      near_prefix_3_numeric_00144_457,
      near_prefix_3_numeric_00145_457,
      near_prefix_3_numeric_00146_457,
      near_prefix_3_numeric_00147_457,
      near_prefix_3_numeric_00148_457,
      near_prefix_3_numeric_00149_457, trivial⟩

theorem near_prefix_3_join_00011_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00150_457,
      near_prefix_3_numeric_00151_457,
      near_prefix_3_numeric_00152_457,
      near_prefix_3_numeric_00153_457,
      near_prefix_3_numeric_00154_457,
      near_prefix_3_numeric_00155_457,
      near_prefix_3_numeric_00156_457,
      near_prefix_3_numeric_00157_457,
      near_prefix_3_numeric_00158_457,
      near_prefix_3_numeric_00159_457,
      near_prefix_3_numeric_00160_457,
      near_prefix_3_numeric_00161_457,
      near_prefix_3_numeric_00162_457,
      near_prefix_3_numeric_00163_457,
      near_prefix_3_numeric_00164_457,
      near_prefix_3_numeric_00165_457, trivial⟩

theorem near_prefix_3_join_00012_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 = [222800780807521697791, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00166_457,
      near_prefix_3_numeric_00167_457,
      near_prefix_3_numeric_00168_457,
      near_prefix_3_numeric_00169_457,
      near_prefix_3_numeric_00170_457,
      near_prefix_3_numeric_00171_457,
      near_prefix_3_numeric_00172_457,
      near_prefix_3_numeric_00173_457,
      near_prefix_3_numeric_00174_457,
      near_prefix_3_numeric_00175_457,
      near_prefix_3_numeric_00176_457,
      near_prefix_3_numeric_00177_457,
      near_prefix_3_numeric_00178_457,
      near_prefix_3_numeric_00179_457, trivial⟩

theorem near_prefix_3_join_00013_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00181_457,
      near_prefix_3_numeric_00182_457,
      near_prefix_3_numeric_00183_457,
      near_prefix_3_numeric_00184_457,
      near_prefix_3_numeric_00185_457,
      near_prefix_3_numeric_00186_457,
      near_prefix_3_numeric_00187_457,
      near_prefix_3_numeric_00188_457,
      near_prefix_3_numeric_00189_457,
      near_prefix_3_numeric_00190_457,
      near_prefix_3_numeric_00191_457,
      near_prefix_3_numeric_00192_457,
      near_prefix_3_numeric_00193_457,
      near_prefix_3_numeric_00194_457,
      near_prefix_3_numeric_00195_457,
      near_prefix_3_numeric_00196_457, trivial⟩

theorem near_prefix_3_join_00014_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00180_457,
      near_prefix_3_join_00013_457,
      near_prefix_3_numeric_00197_457,
      near_prefix_3_numeric_00198_457,
      near_prefix_3_numeric_00199_457,
      near_prefix_3_numeric_00200_457,
      near_prefix_3_numeric_00201_457,
      near_prefix_3_numeric_00202_457,
      near_prefix_3_numeric_00203_457,
      near_prefix_3_numeric_00204_457,
      near_prefix_3_numeric_00205_457,
      near_prefix_3_numeric_00206_457,
      near_prefix_3_numeric_00207_457,
      near_prefix_3_numeric_00208_457,
      near_prefix_3_numeric_00209_457,
      near_prefix_3_numeric_00210_457, trivial⟩

#print axioms near_prefix_3_join_00014_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
