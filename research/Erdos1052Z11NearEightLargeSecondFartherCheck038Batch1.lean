import Erdos1052Z11NearEightLargeSecondFartherCheck038Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck037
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

theorem nearEightLargeSecondFartherBlock58Head3 :
    ((squareSecondFartherHeads58.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head4 :
    ((squareSecondFartherHeads58.drop 4).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Tail :
    (squareSecondFartherHeads58.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58 :
    squareSecondFartherHeads58.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock58Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock58Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock58Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock58Head3
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondFartherBlock58Head4
    (nearEightLargeSecondFartherBlock58Tail)))))

theorem nearEightLargeSecondFartherBlock59Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock59Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock59Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock59Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock59Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
