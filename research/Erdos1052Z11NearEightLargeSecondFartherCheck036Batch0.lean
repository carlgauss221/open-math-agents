import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck035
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

theorem nearEightLargeSecondFartherBlock55Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 177917354031751407391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock55Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock55Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock55Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock55Head2SplitS3
    (nearEightLargeSecondFartherBlock55Head2SplitTail))))

theorem nearEightLargeSecondFartherBlock55Head2 :
    ((squareSecondFartherHeads55.drop 17).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads55.drop 17).take 1 = [(104485412229994807747, 117845041088275939327, 177917354031751407391)])
    nearEightLargeSecondFartherBlock55Head2Split

theorem nearEightLargeSecondFartherBlock55Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head3SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 ([104485412229994807747,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 202913604079687311403) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock55Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock55Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock55Head3SplitS2
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondFartherBlock55Head3SplitS3
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock55Head3SplitS4
    (nearEightLargeSecondFartherBlock55Head3SplitTail)))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
