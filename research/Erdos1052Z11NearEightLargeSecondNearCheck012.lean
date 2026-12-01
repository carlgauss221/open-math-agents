import Erdos1052Z11NearEightLargeSecondNearCheck012Part00
import Erdos1052Z11NearEightLargeSecondNearCheck012Part01
import Erdos1052Z11NearEightLargeSecondNearCheck012Part02
import Erdos1052Z11NearEightLargeSecondNearCheck012Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck011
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

theorem nearEightLargeSecondNearBlock22Head0SplitS3SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitS3SplitT4 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 9).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 45546842632128360292351 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS3SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock22Head0SplitS3SplitT1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS3SplitT2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock22Head0SplitS3SplitT3
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeSecondNearBlock22Head0SplitS3SplitT4
    (nearEightLargeSecondNearBlock22Head0SplitS3SplitTail)))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
