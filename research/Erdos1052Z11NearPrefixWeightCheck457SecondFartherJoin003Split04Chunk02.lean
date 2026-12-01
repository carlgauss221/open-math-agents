import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0048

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

theorem near_prefix_3_join_00019_457_chunk_02 : ([(371358322303947430166527,30,292), (404567556728610157576627,2,264), (407753232717003907530751,17,279), (415567061348713106505727,44,306), (442706750321874050220031,26,288), (456295952696918576534533,1,263), (540157559966330609481727,11,273)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00272_457,
      near_prefix_3_numeric_00273_457,
      near_prefix_3_numeric_00274_457,
      near_prefix_3_numeric_00275_457,
      near_prefix_3_numeric_00276_457,
      near_prefix_3_numeric_00277_457,
      near_prefix_3_numeric_00278_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_02

end OMA.Erdos1052Z11NearPrefixWeightCheck457
