import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0051
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0052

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

theorem near_prefix_3_join_00019_457_chunk_08 : ([(1725364309386117604118881,1,263), (1725369245707127747109217,1,263), (1825183993901852376292147,2,264), (1886828195807397859555327,11,273), (1915688278889500021618687,11,273), (1995983545048621501322707,2,264), (1995983545048621501322743,3,265)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00314_457,
      near_prefix_3_numeric_00315_457,
      near_prefix_3_numeric_00316_457,
      near_prefix_3_numeric_00317_457,
      near_prefix_3_numeric_00318_457,
      near_prefix_3_numeric_00319_457,
      near_prefix_3_numeric_00320_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_08

end OMA.Erdos1052Z11NearPrefixWeightCheck457
