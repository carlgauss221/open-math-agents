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

theorem squareSecondFartherHeads63Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 (nearPrefixProducts 57541523968855453 40509232342592651263 [117845041088275939327,177917354031751407391,222800780807521697791])).drop 0).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (117845041088275939327,177917354031751407391,222800780807521697791)) = true := by
  decide +kernel

theorem squareSecondFartherHeads63Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 (nearPrefixProducts 57541523968855453 40509232342592651263 [117845041088275939327,177917354031751407391,222800780807521697791])).drop 1).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (117845041088275939327,177917354031751407391,222800780807521697791)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
