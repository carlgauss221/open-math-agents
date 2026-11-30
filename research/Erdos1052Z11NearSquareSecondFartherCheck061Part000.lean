import Erdos1052Z11NearSquareSecondFartherCheck060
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

theorem squareSecondFartherHeads49Row0Fourth2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,177917354031751407391,383634630657928331263])).drop 3).take 2).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,383634630657928331263)) = true := by
  decide +kernel

theorem squareSecondFartherHeads49Row0Fourth3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,177917354031751407391,383634630657928331263])).drop 5).take 10).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
