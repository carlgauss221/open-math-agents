import Erdos1052Z11NearSquareSecondFartherCheck054
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareSecondFartherHeads44Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,117845041088275939327,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads44Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,117845041088275939327,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads44Checked :
    squareSecondFartherHeads44.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads44, List.all_cons, List.all_nil, squareSecondFartherHeads44Row0Complete, squareSecondFartherHeads44Row1Complete, squareSecondFartherHeads44Row2Complete, squareSecondFartherHeads44Row3Complete, Bool.and_self]

theorem squareSecondFartherHeads45Checked :
    squareSecondFartherHeads45.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem squareSecondFartherHeads46Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,177917354031751407391,222800780807521697791])).drop 0).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,222800780807521697791)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
