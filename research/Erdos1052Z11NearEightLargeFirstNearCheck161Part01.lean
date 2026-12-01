import Erdos1052Z11NearEightLargeFirstNearCheck161Part00
import Erdos1052Z11NearEightLargeFirstNearCheck160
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

theorem nearEightLargeFirstNearBlock252Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock252Head0SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock252Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock252Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock252Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock252Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock252Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock252Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock252Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock252Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock252Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock252Head0SplitS4
    (nearEightLargeFirstNearBlock252Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock252Head0 :
    ((squareFirstNearHeads252.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads252.drop 0).take 1 = [(383634630657928331263, 487300670404803166207, 648147725985517666303)])
    nearEightLargeFirstNearBlock252Head0Split

theorem nearEightLargeFirstNearBlock252Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 ([383634630657928331263,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 487300670404803166207, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock252Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock252Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock252Head1SplitS2
    (nearEightLargeFirstNearBlock252Head1SplitTail)))

theorem nearEightLargeFirstNearBlock252Head1 :
    ((squareFirstNearHeads252.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads252.drop 1).take 1 = [(383634630657928331263, 487300670404803166207, 842465452428012702013)])
    nearEightLargeFirstNearBlock252Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
