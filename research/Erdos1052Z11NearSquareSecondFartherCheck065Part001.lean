import Erdos1052Z11NearExactTwelveEighthCriticalCheckJoin
import Erdos1052Z11NearSquareSecondFartherCheck065Part001Slice00
import Erdos1052Z11NearSquareSecondFartherCheck065Part001Slice01
import Erdos1052Z11NearSquareSecondFartherCheck065Part001Slice02
import Erdos1052Z11NearSquareSecondFartherCheck065Part001Slice03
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

theorem squareSecondFartherHeads53Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 (nearPrefixProducts 57541523968855453 40509232342592651263 [81018465710462545231,222800780807521697791,383634630657928331263])).drop 2).take 6).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (81018465710462545231,222800780807521697791,383634630657928331263)) = true := by
  exact (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 2) (n := 1) (m := 5)
    squareSecondFartherHeads53Row0Fourth1Subslice00 (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 3) (n := 1) (m := 4)
    squareSecondFartherHeads53Row0Fourth1Subslice01 (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 4) (n := 2) (m := 2)
    squareSecondFartherHeads53Row0Fourth1Subslice02 squareSecondFartherHeads53Row0Fourth1Subslice03)))

end OMA.Erdos1052Z11NearSquareNumerics
