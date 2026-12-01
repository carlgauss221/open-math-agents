import Erdos1052Z11NearEightLargeSecondNearCheck084Part00
import Erdos1052Z11NearEightLargeSecondNearCheck084Part01
import Erdos1052Z11NearEightLargeSecondNearCheck084Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck083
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

theorem nearEightLargeSecondNearBlock144Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 421232720687428272127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock144Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock144Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock144Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock144Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock144Head1SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock144Head1SplitS5
    (nearEightLargeSecondNearBlock144Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock144Head1 :
    ((squareSecondNearHeads144.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads144.drop 1).take 1 = [(342821937246779184127, 421232720687428272127, 648147725985517666303)])
    nearEightLargeSecondNearBlock144Head1Split

theorem nearEightLargeSecondNearBlock144Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 891203123142730227457 ([342821937246779184127,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 421232720687428272127, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock144Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock144Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock144Head2SplitS2
    (nearEightLargeSecondNearBlock144Head2SplitTail)))

theorem nearEightLargeSecondNearBlock144Head2 :
    ((squareSecondNearHeads144.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads144.drop 2).take 1 = [(342821937246779184127, 421232720687428272127, 891203123142730227457)])
    nearEightLargeSecondNearBlock144Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
