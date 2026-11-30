import Erdos1052Z11NearExactTwelveEighthCriticalCheckJoin
import Erdos1052Z11NearSquareSecondFartherCheck074Part004Slice00
import Erdos1052Z11NearSquareSecondFartherCheck074Part004Slice01
import Erdos1052Z11NearSquareSecondFartherCheck074Part004Slice02
import Erdos1052Z11NearSquareSecondFartherCheck074Part004Slice03
import Erdos1052Z11NearSquareSecondFartherCheck074Part004Slice04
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

theorem squareSecondFartherHeads61Row8Fourth0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523968855453 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 0).take 10).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true := by
  exact (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 0) (n := 1) (m := 9)
    squareSecondFartherHeads61Row8Fourth0Subslice00 (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 1) (n := 1) (m := 8)
    squareSecondFartherHeads61Row8Fourth0Subslice01 (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 2) (n := 1) (m := 7)
    squareSecondFartherHeads61Row8Fourth0Subslice02 (OMA.Erdos1052Z11NearExactTwelveEighthCritical.verified_adjacent_slices (i := 3) (n := 2) (m := 5)
    squareSecondFartherHeads61Row8Fourth0Subslice03 squareSecondFartherHeads61Row8Fourth0Subslice04))))

end OMA.Erdos1052Z11NearSquareNumerics
