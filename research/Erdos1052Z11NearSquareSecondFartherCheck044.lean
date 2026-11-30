import Erdos1052Z11NearSquareSecondFartherCheck043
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

theorem squareSecondFartherHeads35Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads35Row11Fourth0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,104485412229994807747,648147725985517666303])).drop 0).take 3).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,648147725985517666303)) = true := by
  decide +kernel

theorem squareSecondFartherHeads35Row11Fourth1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,104485412229994807747,648147725985517666303])).drop 3).take 8).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,648147725985517666303)) = true := by
  decide +kernel

theorem squareSecondFartherHeads35Row11Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,648147725985517666303) = true := by
  unfold squareHeadCheck
  change ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,104485412229994807747,648147725985517666303])).drop 0).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,648147725985517666303)) = true
  refine all_of_parent_slice squareSecondFartherHeads35Row11Fourth0 ?_
  change ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,104485412229994807747,648147725985517666303])).drop 3).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,648147725985517666303)) = true
  refine all_of_parent_slice squareSecondFartherHeads35Row11Fourth1 ?_
  change ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,104485412229994807747,648147725985517666303])).drop 11).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,104485412229994807747,648147725985517666303)) = true
  decide +kernel

theorem squareSecondFartherHeads35Checked :
    squareSecondFartherHeads35.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads35, List.all_cons, List.all_nil, squareSecondFartherHeads35Row0Complete, squareSecondFartherHeads35Row1Complete, squareSecondFartherHeads35Row2Complete, squareSecondFartherHeads35Row3Complete, squareSecondFartherHeads35Row4Complete, squareSecondFartherHeads35Row5Complete, squareSecondFartherHeads35Row6Complete, squareSecondFartherHeads35Row7Complete, squareSecondFartherHeads35Row8Complete, squareSecondFartherHeads35Row9Complete, squareSecondFartherHeads35Row10Complete, squareSecondFartherHeads35Row11Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
