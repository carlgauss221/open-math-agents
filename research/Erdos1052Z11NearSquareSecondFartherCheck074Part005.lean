import Erdos1052Z11NearSquareSecondFartherCheck074Part004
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

theorem squareSecondFartherHeads61Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791) = true := by
  unfold squareHeadCheck
  change ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523968855453 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 0).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true
  refine all_of_parent_slice squareSecondFartherHeads61Row8Fourth0 ?_
  change ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523968855453 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 10).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true
  decide +kernel

theorem squareSecondFartherHeads61Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (104485412229994807747,202913604079687311403,314422407899058274303) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
