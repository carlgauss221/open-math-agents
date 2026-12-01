import Erdos1052Z11NearEightLargeFirstNearCheck037Part00
import Erdos1052Z11NearEightLargeFirstNearCheck037Part01
import Erdos1052Z11NearEightLargeFirstNearCheck036
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock60Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock60Head0SplitS7SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock60Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock60Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock60Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1 = [17520646718308761651703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock60Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock60Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2190080839788595206463, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock60Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock60Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock60Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock60Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock60Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock60Head0SplitS5
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeFirstNearBlock60Head0SplitS6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock60Head0SplitS7
    (nearEightLargeFirstNearBlock60Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock60Head0 :
    ((squareFirstNearHeads60.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads60.drop 0).take 1 = [(117845041088275939327, 2190080839788595206463, 2721148123422585257983)])
    nearEightLargeFirstNearBlock60Head0Split

theorem nearEightLargeFirstNearBlock60Tail :
    (squareFirstNearHeads60.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60 :
    squareFirstNearHeads60.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock60Head0
    (nearEightLargeFirstNearBlock60Tail)

theorem nearEightLargeFirstNearBlock61Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock61Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock61Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock61Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock61Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock61Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock61Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
