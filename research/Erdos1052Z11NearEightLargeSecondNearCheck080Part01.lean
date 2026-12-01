import Erdos1052Z11NearEightLargeSecondNearCheck080Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck079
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

theorem nearEightLargeSecondNearBlock137Head7SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head7SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head7SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head7SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head7SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 648147725985517666303 ([314422407899058274303,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head7Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock137Head7SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock137Head7SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock137Head7SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock137Head7SplitS3
    (nearEightLargeSecondNearBlock137Head7SplitTail))))

theorem nearEightLargeSecondNearBlock137Head7 :
    ((squareSecondNearHeads137.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads137.drop 11).take 1 = [(314422407899058274303, 487300670404803166207, 648147725985517666303)])
    nearEightLargeSecondNearBlock137Head7Split

theorem nearEightLargeSecondNearBlock137Head8SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 891203123142730227457 ([314422407899058274303,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 891203123142730227457 ([314422407899058274303,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head8SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 891203123142730227457 ([314422407899058274303,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 891203123142730227457 ([314422407899058274303,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head8SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 891203123142730227457 ([314422407899058274303,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 891203123142730227457 ([314422407899058274303,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head8Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 487300670404803166207, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock137Head8SplitS0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock137Head8SplitS1
    (nearEightLargeSecondNearBlock137Head8SplitTail))

theorem nearEightLargeSecondNearBlock137Head8 :
    ((squareSecondNearHeads137.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads137.drop 12).take 1 = [(314422407899058274303, 487300670404803166207, 891203123142730227457)])
    nearEightLargeSecondNearBlock137Head8Split

theorem nearEightLargeSecondNearBlock137Tail :
    (squareSecondNearHeads137.drop 13).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137 :
    squareSecondNearHeads137.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock137Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock137Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock137Head2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock137Head3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock137Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock137Head5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock137Head6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock137Head7
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeSecondNearBlock137Head8
    (nearEightLargeSecondNearBlock137Tail)))))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
