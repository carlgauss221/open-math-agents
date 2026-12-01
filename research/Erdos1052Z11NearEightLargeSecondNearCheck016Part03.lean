import Erdos1052Z11NearEightLargeSecondNearCheck016Part00
import Erdos1052Z11NearEightLargeSecondNearCheck016Part01
import Erdos1052Z11NearEightLargeSecondNearCheck016Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck015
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

theorem nearEightLargeSecondNearBlock29Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock29Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock29Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock29Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1994594657339799240703, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock29Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock29Head2SplitS1
    (nearEightLargeSecondNearBlock29Head2SplitTail))

theorem nearEightLargeSecondNearBlock29Head2 :
    ((squareSecondNearHeads29.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads29.drop 2).take 1 = [(117845041088275939327, 1994594657339799240703, 8439961874473915773151)])
    nearEightLargeSecondNearBlock29Head2Split

theorem nearEightLargeSecondNearBlock29Head3 :
    ((squareSecondNearHeads29.drop 3).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock29Tail :
    (squareSecondNearHeads29.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock29 :
    squareSecondNearHeads29.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock29Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock29Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock29Head2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock29Head3
    (nearEightLargeSecondNearBlock29Tail))))

theorem nearEightLargeSecondNearBlock30Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock30Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
