import Erdos1052Z11NearEightLargeFirstNearCheck081Part00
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

theorem nearEightLargeFirstNearBlock131Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock131Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock131Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock131Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock131Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock131Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock131Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1729323243444820508671 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1729323243444820508671 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1729323243444820508671 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1729323243444820508671 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1729323243444820508671 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstNearBlock131Head0SplitS5SplitT0
    (nearEightLargeFirstNearBlock131Head0SplitS5SplitTail)

theorem nearEightLargeFirstNearBlock131Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock131Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock131Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 574669824898593973831, 1149339649797187947661) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock131Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock131Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock131Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock131Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock131Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock131Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock131Head0SplitS6
    (nearEightLargeFirstNearBlock131Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock131Head0 :
    ((squareFirstNearHeads131.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads131.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 1149339649797187947661)])
    nearEightLargeFirstNearBlock131Head0Split

theorem nearEightLargeFirstNearBlock131Tail :
    (squareFirstNearHeads131.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock131 :
    squareFirstNearHeads131.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock131Head0
    (nearEightLargeFirstNearBlock131Tail)

theorem nearEightLargeFirstNearBlock132Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock132Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock132Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
