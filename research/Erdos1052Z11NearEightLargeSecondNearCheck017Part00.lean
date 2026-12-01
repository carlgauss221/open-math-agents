import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck016
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock30Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock30Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock30Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock30Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock30Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock30Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock30Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2190080839788595206463, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock30Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock30Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock30Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock30Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock30Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock30Head0SplitS5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock30Head0SplitS6
    (nearEightLargeSecondNearBlock30Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock30Head0 :
    ((squareSecondNearHeads30.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads30.drop 0).take 1 = [(117845041088275939327, 2190080839788595206463, 2721148123422585257983)])
    nearEightLargeSecondNearBlock30Head0Split

theorem nearEightLargeSecondNearBlock30Tail :
    (squareSecondNearHeads30.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30 :
    squareSecondNearHeads30.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock30Head0
    (nearEightLargeSecondNearBlock30Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
