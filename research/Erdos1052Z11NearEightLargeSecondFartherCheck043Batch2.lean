import Erdos1052Z11NearEightLargeSecondFartherCheck043Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck042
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

theorem nearEightLargeSecondFartherBlock66Head2 :
    ((squareSecondFartherHeads66.drop 2).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head3 :
    ((squareSecondFartherHeads66.drop 5).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head4 :
    ((squareSecondFartherHeads66.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Tail :
    (squareSecondFartherHeads66.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66 :
    squareSecondFartherHeads66.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock66Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock66Head1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondFartherBlock66Head2
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeSecondFartherBlock66Head3
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeSecondFartherBlock66Head4
    (nearEightLargeSecondFartherBlock66Tail)))))

theorem nearEightLargeSecondFartherBlock67Head0 :
    ((squareSecondFartherHeads67.drop 0).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock67Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock67Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock67Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock67Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [314422407899058274303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock67Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock67Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
