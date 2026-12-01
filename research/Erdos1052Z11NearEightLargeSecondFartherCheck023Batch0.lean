import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck022
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem nearEightLargeSecondFartherBlock33Head9SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head9SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head9SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head9Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock33Head9SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeSecondFartherBlock33Head9SplitS1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondFartherBlock33Head9SplitS2
    (nearEightLargeSecondFartherBlock33Head9SplitTail)))

theorem nearEightLargeSecondFartherBlock33Head9 :
    ((squareSecondFartherHeads33.drop 18).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads33.drop 18).take 1 = [(70243201813508792023, 383634630657928331263, 487300670404803166207)])
    nearEightLargeSecondFartherBlock33Head9Split

theorem nearEightLargeSecondFartherBlock33Tail :
    (squareSecondFartherHeads33.drop 19).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33 :
    squareSecondFartherHeads33.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock33Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock33Head1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondFartherBlock33Head2
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock33Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock33Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock33Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondFartherBlock33Head6
    (all_of_parent_slice (i := 12) (k := 3) nearEightLargeSecondFartherBlock33Head7
    (all_of_parent_slice (i := 15) (k := 3) nearEightLargeSecondFartherBlock33Head8
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeSecondFartherBlock33Head9
    (nearEightLargeSecondFartherBlock33Tail))))))))))

theorem nearEightLargeSecondFartherBlock34Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 383634630657928331263, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock34Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock34Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock34Head0SplitS2
    (nearEightLargeSecondFartherBlock34Head0SplitTail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
