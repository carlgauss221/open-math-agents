import Erdos1052Z11NearEightLargeFirstNearCheck027Part00
import Erdos1052Z11NearEightLargeFirstNearCheck026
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

theorem nearEightLargeFirstNearBlock43Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock43Head0SplitS7SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock43Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock43Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock43Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock43Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock43Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock43Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock43Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock43Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1684930904856882839551, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock43Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstNearBlock43Head0SplitS8
    (all_of_parent_slice (i := 11) (k := 4) nearEightLargeFirstNearBlock43Head0SplitS9
    (nearEightLargeFirstNearBlock43Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock43Head0 :
    ((squareFirstNearHeads43.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads43.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 4380161736887551497871)])
    nearEightLargeFirstNearBlock43Head0Split

theorem nearEightLargeFirstNearBlock43Tail :
    (squareFirstNearHeads43.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock43 :
    squareFirstNearHeads43.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock43Head0
    (nearEightLargeFirstNearBlock43Tail)

theorem nearEightLargeFirstNearBlock44Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
