import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0049

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

open OMA.Erdos1052Z11NearPrefixWeightCheck488
  (ScoredRow488 nearPrefixWeight488 near_prefix_checks_append_488)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

theorem near_prefix_3_join_00019_457_chunk_04 : ([(658515961526949865406407,3,265), (663703262391977082609661,1,263), (728749472552481559764967,3,265), (742716643947270102843391,28,290), (742716644607516903211183,4,266), (753362440862735168443087,4,266), (770908455605585512674931,2,264)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00286_457,
      near_prefix_3_numeric_00287_457,
      near_prefix_3_numeric_00288_457,
      near_prefix_3_numeric_00289_457,
      near_prefix_3_numeric_00290_457,
      near_prefix_3_numeric_00291_457,
      near_prefix_3_numeric_00292_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_04

end OMA.Erdos1052Z11NearPrefixWeightCheck457
