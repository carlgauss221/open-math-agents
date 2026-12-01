import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0048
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

theorem near_prefix_3_join_00019_457_chunk_03 : ([(543963354843812085433501,1,263), (560660694985880372854783,14,276), (571404709088399468910847,8,270), (593095670727597189855691,2,264), (593095678509320931910591,6,268), (627406935769849692972061,1,263), (627406998753661823172607,14,276)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 false 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231, 117845041088275939327, 383634630657928331263, 1371287748987116736511]) row.1) (174 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00279_457,
      near_prefix_3_numeric_00280_457,
      near_prefix_3_numeric_00281_457,
      near_prefix_3_numeric_00282_457,
      near_prefix_3_numeric_00283_457,
      near_prefix_3_numeric_00284_457,
      near_prefix_3_numeric_00285_457, trivial⟩

#print axioms near_prefix_3_join_00019_457_chunk_03

end OMA.Erdos1052Z11NearPrefixWeightCheck457
