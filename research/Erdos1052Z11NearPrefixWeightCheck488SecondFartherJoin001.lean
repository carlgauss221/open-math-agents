import Erdos1052Z11NearPrefixWeightCheck488SecondFartherJoin000
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0032
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0045
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0046
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0047
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0048
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0049
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0050
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0051
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0052
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0053
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0054
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0055
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0056
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0057
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0058
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0059
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0060
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0061
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0062
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0063
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0064
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0065
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0066
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0067
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0068
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0069
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0070
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0071
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0072
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0073
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0074
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherPage0075

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00018_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 81018465710462545231 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 81018465710462545231 = [104485412229994807747, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00185_488,
      near_prefix_3_join_00014_488,
      near_prefix_3_join_00015_488,
      near_prefix_3_join_00016_488,
      near_prefix_3_join_00017_488,
      near_prefix_3_numeric_00263_488,
      near_prefix_3_numeric_00264_488,
      near_prefix_3_numeric_00265_488,
      near_prefix_3_numeric_00266_488,
      near_prefix_3_numeric_00267_488,
      near_prefix_3_numeric_00268_488,
      near_prefix_3_numeric_00269_488,
      near_prefix_3_numeric_00270_488,
      near_prefix_3_numeric_00271_488,
      near_prefix_3_numeric_00272_488, trivial⟩

theorem near_prefix_3_join_00019_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00273_488,
      near_prefix_3_numeric_00274_488,
      near_prefix_3_numeric_00275_488,
      near_prefix_3_numeric_00276_488,
      near_prefix_3_numeric_00277_488,
      near_prefix_3_numeric_00278_488,
      near_prefix_3_numeric_00279_488,
      near_prefix_3_numeric_00280_488,
      near_prefix_3_numeric_00281_488,
      near_prefix_3_numeric_00282_488,
      near_prefix_3_numeric_00283_488,
      near_prefix_3_numeric_00284_488,
      near_prefix_3_numeric_00285_488,
      near_prefix_3_numeric_00286_488,
      near_prefix_3_numeric_00287_488,
      near_prefix_3_numeric_00288_488,
      near_prefix_3_numeric_00289_488, trivial⟩

theorem near_prefix_3_join_00020_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00290_488,
      near_prefix_3_numeric_00291_488,
      near_prefix_3_numeric_00292_488,
      near_prefix_3_numeric_00293_488,
      near_prefix_3_numeric_00294_488,
      near_prefix_3_numeric_00295_488,
      near_prefix_3_numeric_00296_488,
      near_prefix_3_numeric_00297_488,
      near_prefix_3_numeric_00298_488,
      near_prefix_3_numeric_00299_488,
      near_prefix_3_numeric_00300_488, trivial⟩

theorem near_prefix_3_join_00021_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00302_488,
      near_prefix_3_numeric_00303_488,
      near_prefix_3_numeric_00304_488,
      near_prefix_3_numeric_00305_488,
      near_prefix_3_numeric_00306_488,
      near_prefix_3_numeric_00307_488,
      near_prefix_3_numeric_00308_488,
      near_prefix_3_numeric_00309_488,
      near_prefix_3_numeric_00310_488, trivial⟩

theorem near_prefix_3_join_00022_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 104485412229994807747 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 104485412229994807747 = [117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00019_488,
      near_prefix_3_join_00020_488,
      near_prefix_3_numeric_00301_488,
      near_prefix_3_join_00021_488,
      near_prefix_3_numeric_00311_488,
      near_prefix_3_numeric_00312_488,
      near_prefix_3_numeric_00313_488,
      near_prefix_3_numeric_00314_488,
      near_prefix_3_numeric_00315_488,
      near_prefix_3_numeric_00316_488, trivial⟩

theorem near_prefix_3_join_00023_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00317_488,
      near_prefix_3_numeric_00318_488,
      near_prefix_3_numeric_00319_488,
      near_prefix_3_numeric_00320_488,
      near_prefix_3_numeric_00321_488,
      near_prefix_3_numeric_00322_488,
      near_prefix_3_numeric_00323_488,
      near_prefix_3_numeric_00324_488,
      near_prefix_3_numeric_00325_488,
      near_prefix_3_numeric_00326_488,
      near_prefix_3_numeric_00327_488,
      near_prefix_3_numeric_00328_488,
      near_prefix_3_numeric_00329_488, trivial⟩

theorem near_prefix_3_join_00024_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00330_488,
      near_prefix_3_numeric_00331_488,
      near_prefix_3_numeric_00332_488,
      near_prefix_3_numeric_00333_488,
      near_prefix_3_numeric_00334_488,
      near_prefix_3_numeric_00335_488,
      near_prefix_3_numeric_00336_488,
      near_prefix_3_numeric_00337_488,
      near_prefix_3_numeric_00338_488,
      near_prefix_3_numeric_00339_488,
      near_prefix_3_numeric_00340_488, trivial⟩

theorem near_prefix_3_join_00025_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00341_488,
      near_prefix_3_numeric_00342_488,
      near_prefix_3_numeric_00343_488,
      near_prefix_3_numeric_00344_488,
      near_prefix_3_numeric_00345_488,
      near_prefix_3_numeric_00346_488,
      near_prefix_3_numeric_00347_488,
      near_prefix_3_numeric_00348_488,
      near_prefix_3_numeric_00349_488,
      near_prefix_3_numeric_00350_488,
      near_prefix_3_numeric_00351_488, trivial⟩

theorem near_prefix_3_join_00026_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 117845041088275939327 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00023_488,
      near_prefix_3_join_00024_488,
      near_prefix_3_join_00025_488,
      near_prefix_3_numeric_00352_488,
      near_prefix_3_numeric_00353_488,
      near_prefix_3_numeric_00354_488,
      near_prefix_3_numeric_00355_488,
      near_prefix_3_numeric_00356_488,
      near_prefix_3_numeric_00357_488,
      near_prefix_3_numeric_00358_488, trivial⟩

theorem near_prefix_3_join_00027_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 177917354031751407391 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00359_488,
      near_prefix_3_numeric_00360_488,
      near_prefix_3_numeric_00361_488,
      near_prefix_3_numeric_00362_488,
      near_prefix_3_numeric_00363_488,
      near_prefix_3_numeric_00364_488,
      near_prefix_3_numeric_00365_488,
      near_prefix_3_numeric_00366_488, trivial⟩

theorem near_prefix_3_join_00028_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 202913604079687311403 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00367_488,
      near_prefix_3_numeric_00368_488,
      near_prefix_3_numeric_00369_488,
      near_prefix_3_numeric_00370_488,
      near_prefix_3_numeric_00371_488,
      near_prefix_3_numeric_00372_488,
      near_prefix_3_numeric_00373_488, trivial⟩

theorem near_prefix_3_join_00029_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 222800780807521697791 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00374_488,
      near_prefix_3_numeric_00375_488,
      near_prefix_3_numeric_00376_488,
      near_prefix_3_numeric_00377_488,
      near_prefix_3_numeric_00378_488,
      near_prefix_3_numeric_00379_488, trivial⟩

theorem near_prefix_3_join_00030_488 : nearPrefixProfileCheck488 57541523968855453 40509232342592651263  = true := by
  unfold nearPrefixProfileCheck488
  have hChoices : nearPrefixFirstChoices488 57541523968855453 40509232342592651263  = [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00005_488,
      near_prefix_3_join_00012_488,
      near_prefix_3_join_00018_488,
      near_prefix_3_join_00022_488,
      near_prefix_3_join_00026_488,
      near_prefix_3_join_00027_488,
      near_prefix_3_join_00028_488,
      near_prefix_3_join_00029_488,
      near_prefix_3_numeric_00380_488,
      near_prefix_3_numeric_00381_488,
      near_prefix_3_numeric_00382_488,
      near_prefix_3_numeric_00383_488,
      near_prefix_3_numeric_00384_488, trivial⟩

#print axioms near_prefix_3_join_00030_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
