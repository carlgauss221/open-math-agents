import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0050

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

theorem near_prefix_3_join_00019_457_chunk_05 : ([(785683723539058710806527,42,304), (791219425227363033347071,10,272), (809135113457220315153253,1,263), (836992449827293126197247,20,282), (855944496988117465063423,13,275), (884853459267654991628287,11,273), (885413500643748100440061,1,263)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00293_457,
      near_prefix_3_numeric_00294_457,
      near_prefix_3_numeric_00295_457,
      near_prefix_3_numeric_00296_457,
      near_prefix_3_numeric_00297_457,
      near_prefix_3_numeric_00298_457,
      near_prefix_3_numeric_00299_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_05

end OMA.Erdos1052Z11NearPrefixWeightCheck457
