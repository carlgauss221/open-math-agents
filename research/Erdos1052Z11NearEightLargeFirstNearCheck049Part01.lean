import Erdos1052Z11NearEightLargeFirstNearCheck049Part00
import Erdos1052Z11NearEightLargeFirstNearCheck048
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

theorem nearEightLargeFirstNearBlock81Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 342821937246779184127, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock81Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock81Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock81Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock81Head0SplitS3
    (nearEightLargeFirstNearBlock81Head0SplitTail))))

theorem nearEightLargeFirstNearBlock81Head0 :
    ((squareFirstNearHeads81.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads81.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 2721148123422585257983)])
    nearEightLargeFirstNearBlock81Head0Split

theorem nearEightLargeFirstNearBlock81Head1 :
    ((squareFirstNearHeads81.drop 1).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Tail :
    (squareFirstNearHeads81.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81 :
    squareFirstNearHeads81.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock81Head0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock81Head1
    (nearEightLargeFirstNearBlock81Tail))

theorem nearEightLargeFirstNearBlock82Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 87762156118087246450687 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 87762156118087246450687 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 87762156118087246450687 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 87762156118087246450687 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
