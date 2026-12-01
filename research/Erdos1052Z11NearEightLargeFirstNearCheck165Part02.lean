import Erdos1052Z11NearEightLargeFirstNearCheck165Part00
import Erdos1052Z11NearEightLargeFirstNearCheck165Part01
import Erdos1052Z11NearEightLargeFirstNearCheck164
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

theorem nearEightLargeFirstNearBlock259Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock259Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock259Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock259Head0SplitS2
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock259Head0SplitS3
    (nearEightLargeFirstNearBlock259Head0SplitTail))))

theorem nearEightLargeFirstNearBlock259Head0 :
    ((squareFirstNearHeads259.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads259.drop 0).take 1 = [(421232720687428272127, 487300670404803166207, 574669824898593973831)])
    nearEightLargeFirstNearBlock259Head0Split

theorem nearEightLargeFirstNearBlock259Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock259Head1SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock259Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock259Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock259Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock259Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock259Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock259Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock259Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock259Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock259Head1SplitS3
    (nearEightLargeFirstNearBlock259Head1SplitTail))))

theorem nearEightLargeFirstNearBlock259Head1 :
    ((squareFirstNearHeads259.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads259.drop 1).take 1 = [(421232720687428272127, 487300670404803166207, 648147725985517666303)])
    nearEightLargeFirstNearBlock259Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
