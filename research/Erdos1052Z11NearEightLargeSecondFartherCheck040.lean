import Erdos1052Z11NearEightLargeSecondFartherCheck040Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck039
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeSecondFartherBlock62Head2SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 487300670404803166207 (extendProducts ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock62Head2SplitS4SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondFartherBlock62Head2SplitS4SplitT1
    (nearEightLargeSecondFartherBlock62Head2SplitS4SplitTail))

theorem nearEightLargeSecondFartherBlock62Head2SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock62Head2SplitS4Split)

theorem nearEightLargeSecondFartherBlock62Head2SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62Head2SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62Head2SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62Head2SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 ([117845041088275939327,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 177917354031751407391, 202913604079687311403) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock62Head2SplitS7
    (all_of_parent_slice (i := 8) (k := 7) nearEightLargeSecondFartherBlock62Head2SplitS8
    (nearEightLargeSecondFartherBlock62Head2SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock62Head2 :
    ((squareSecondFartherHeads62.drop 16).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads62.drop 16).take 1 = [(117845041088275939327, 177917354031751407391, 202913604079687311403)])
    nearEightLargeSecondFartherBlock62Head2Split

theorem nearEightLargeSecondFartherBlock62Tail :
    (squareSecondFartherHeads62.drop 17).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62 :
    squareSecondFartherHeads62.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock62Head0
    (all_of_parent_slice (i := 7) (k := 9) nearEightLargeSecondFartherBlock62Head1
    (all_of_parent_slice (i := 16) (k := 1) nearEightLargeSecondFartherBlock62Head2
    (nearEightLargeSecondFartherBlock62Tail)))

theorem nearEightLargeSecondFartherBlock63Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
