import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0047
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

theorem near_prefix_3_join_00019_457_chunk_01 : ([(296547835363798594927867,2,264), (296547839236551427688413,1,263), (313703467884924846486031,4,266), (331851631195988541304831,12,274), (331851635537959957370323,2,264), (331851635704416170934271,20,282), (371358321973635051420991,6,268)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00265_457,
      near_prefix_3_numeric_00266_457,
      near_prefix_3_numeric_00267_457,
      near_prefix_3_numeric_00268_457,
      near_prefix_3_numeric_00269_457,
      near_prefix_3_numeric_00270_457,
      near_prefix_3_numeric_00271_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_01

end OMA.Erdos1052Z11NearPrefixWeightCheck457
