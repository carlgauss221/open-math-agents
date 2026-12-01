import Erdos1052Z11NearEightLargeFirstNearCheck105Part00
import Erdos1052Z11NearEightLargeFirstNearCheck104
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

theorem nearEightLargeFirstNearBlock165Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock165Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock165Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock165Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock165Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock165Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock165Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock165Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock165Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock165Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock165Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock165Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock165Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock165Head0SplitS6
    (nearEightLargeFirstNearBlock165Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock165Head0 :
    ((squareFirstNearHeads165.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads165.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 527497616439822516223)])
    nearEightLargeFirstNearBlock165Head0Split

theorem nearEightLargeFirstNearBlock165Tail :
    (squareFirstNearHeads165.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165 :
    squareFirstNearHeads165.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock165Head0
    (nearEightLargeFirstNearBlock165Tail)

theorem nearEightLargeFirstNearBlock166Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock166Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
