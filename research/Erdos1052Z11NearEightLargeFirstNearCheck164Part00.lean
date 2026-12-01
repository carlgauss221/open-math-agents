import Erdos1052Z11NearEightLargeFirstNearCheck163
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

theorem nearEightLargeFirstNearBlock256Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock256Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock256Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock256Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock256Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock256Head0SplitS4
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock256Head0SplitS5
    (nearEightLargeFirstNearBlock256Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock256Head0 :
    ((squareFirstNearHeads256.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads256.drop 0).take 1 = [(383634630657928331263, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock256Head0Split

theorem nearEightLargeFirstNearBlock256Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 842465452428012702013 ([383634630657928331263,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 574669824898593973831, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock256Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock256Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock256Head1SplitS2
    (nearEightLargeFirstNearBlock256Head1SplitTail)))

theorem nearEightLargeFirstNearBlock256Head1 :
    ((squareFirstNearHeads256.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads256.drop 1).take 1 = [(383634630657928331263, 574669824898593973831, 842465452428012702013)])
    nearEightLargeFirstNearBlock256Head1Split

theorem nearEightLargeFirstNearBlock256Head2 :
    ((squareFirstNearHeads256.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
