import Erdos1052Z11NearEightLargeSecondFartherCheck016Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck015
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

theorem nearEightLargeSecondFartherBlock25Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 942757631008264484863 (extendProducts ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock25Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock25Head0SplitS5SplitT1
    (nearEightLargeSecondFartherBlock25Head0SplitS5SplitTail))

theorem nearEightLargeSecondFartherBlock25Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock25Head0SplitS5Split)

theorem nearEightLargeSecondFartherBlock25Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock25Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock25Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock25Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 177917354031751407391, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock25Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock25Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock25Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock25Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock25Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock25Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock25Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondFartherBlock25Head0SplitS7
    (nearEightLargeSecondFartherBlock25Head0SplitTail))))))))

theorem nearEightLargeSecondFartherBlock25Head0 :
    ((squareSecondFartherHeads25.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads25.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 487300670404803166207)])
    nearEightLargeSecondFartherBlock25Head0Split

theorem nearEightLargeSecondFartherBlock25Tail :
    (squareSecondFartherHeads25.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
