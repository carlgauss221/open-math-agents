import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck055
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

theorem nearEightLargeSecondNearBlock99Head4 :
    ((squareSecondNearHeads99.drop 4).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head5 :
    ((squareSecondNearHeads99.drop 7).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Tail :
    (squareSecondNearHeads99.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99 :
    squareSecondNearHeads99.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock99Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock99Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock99Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock99Head3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock99Head4
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondNearBlock99Head5
    (nearEightLargeSecondNearBlock99Tail))))))

theorem nearEightLargeSecondNearBlock100Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 11).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock100Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock100Head0SplitS0SplitT1
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock100Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock100Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock100Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock100Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock100Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4633559988187553595391 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
