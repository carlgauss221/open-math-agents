import Erdos1052Z11NearEightLargeFirstNearCheck063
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

theorem nearEightLargeFirstNearBlock103Tail :
    (squareFirstNearHeads103.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103 :
    squareFirstNearHeads103.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock103Head0
    (nearEightLargeFirstNearBlock103Tail)

theorem nearEightLargeFirstNearBlock104Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock104Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock104Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock104Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock104Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock104Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock104Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock104Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock104Head0SplitS0SplitT2
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock104Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock104Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock104Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock104Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock104Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 9803234355525965987071 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 9803234355525965987071 (extendProducts ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
