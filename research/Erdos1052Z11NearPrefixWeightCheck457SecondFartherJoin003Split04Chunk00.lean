import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0047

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

theorem near_prefix_3_join_00019_457_chunk_00 : ([(235853524475924732444413,1,263), (239461034749679768948911,4,266), (241345950371531281301503,15,277), (249497943131077687665343,6,268), (255308116139494302809983,7,269), (264999785091355018394623,10,272), (271981677421906042716751,4,266)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00258_457,
      near_prefix_3_numeric_00259_457,
      near_prefix_3_numeric_00260_457,
      near_prefix_3_numeric_00261_457,
      near_prefix_3_numeric_00262_457,
      near_prefix_3_numeric_00263_457,
      near_prefix_3_numeric_00264_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_00

end OMA.Erdos1052Z11NearPrefixWeightCheck457
