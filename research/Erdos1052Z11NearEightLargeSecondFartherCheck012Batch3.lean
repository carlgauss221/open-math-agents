import Erdos1052Z11NearEightLargeSecondFartherCheck012Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck011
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

theorem nearEightLargeSecondFartherBlock19Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock19Head0SplitS3SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock19Head0SplitS3SplitT1
    (nearEightLargeSecondFartherBlock19Head0SplitS3SplitTail))

theorem nearEightLargeSecondFartherBlock19Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock19Head0SplitS3Split)

theorem nearEightLargeSecondFartherBlock19Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 12).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock19Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock19Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock19Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock19Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock19Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeSecondFartherBlock19Head0SplitS5
    (all_of_parent_slice (i := 12) (k := 2) nearEightLargeSecondFartherBlock19Head0SplitS6
    (nearEightLargeSecondFartherBlock19Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock19Head0 :
    ((squareSecondFartherHeads19.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads19.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1197513616878056488663)])
    nearEightLargeSecondFartherBlock19Head0Split

theorem nearEightLargeSecondFartherBlock19Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
