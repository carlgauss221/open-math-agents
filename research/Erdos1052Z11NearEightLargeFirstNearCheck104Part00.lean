import Erdos1052Z11NearEightLargeFirstNearCheck103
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

theorem nearEightLargeFirstNearBlock163Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 9803234355530954362111 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock163Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock163Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock163Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock163Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock163Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock163Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock163Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock163Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock163Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock163Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock163Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock163Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock163Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock163Head0SplitS5
    (nearEightLargeFirstNearBlock163Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock163Head0 :
    ((squareFirstNearHeads163.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads163.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 487300670404803166207)])
    nearEightLargeFirstNearBlock163Head0Split

theorem nearEightLargeFirstNearBlock163Tail :
    (squareFirstNearHeads163.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock163 :
    squareFirstNearHeads163.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock163Head0
    (nearEightLargeFirstNearBlock163Tail)

theorem nearEightLargeFirstNearBlock164Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)).drop 7).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock164Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock164Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock164Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock164Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock164Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock164Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock164Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
