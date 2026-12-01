import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0050
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0051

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

theorem near_prefix_3_join_00019_457_chunk_06 : ([(1159193297435673647611903,15,277), (1176923785993362137022463,17,279), (1176923801435214492729343,21,283), (1184353236669837087358207,8,270), (1186191341455798014309631,8,270), (1254813997384964160260863,8,270), (1254813997507323646333951,10,272)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00300_457,
      near_prefix_3_numeric_00301_457,
      near_prefix_3_numeric_00302_457,
      near_prefix_3_numeric_00303_457,
      near_prefix_3_numeric_00304_457,
      near_prefix_3_numeric_00305_457,
      near_prefix_3_numeric_00306_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_06

end OMA.Erdos1052Z11NearPrefixWeightCheck457
