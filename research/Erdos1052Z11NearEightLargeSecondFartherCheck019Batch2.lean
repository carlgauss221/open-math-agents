import Erdos1052Z11NearEightLargeSecondFartherCheck019Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck018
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

theorem nearEightLargeSecondFartherBlock29Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 202913604079687311403, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock29Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock29Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock29Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock29Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock29Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock29Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock29Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondFartherBlock29Head0SplitS7
    (nearEightLargeSecondFartherBlock29Head0SplitTail))))))))

theorem nearEightLargeSecondFartherBlock29Head0 :
    ((squareSecondFartherHeads29.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads29.drop 0).take 1 = [(70243201813508792023, 202913604079687311403, 383634630657928331263)])
    nearEightLargeSecondFartherBlock29Head0Split

theorem nearEightLargeSecondFartherBlock29Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 202913604079687311403, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock29Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock29Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock29Head1SplitS2
    (nearEightLargeSecondFartherBlock29Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock29Head1 :
    ((squareSecondFartherHeads29.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads29.drop 1).take 1 = [(70243201813508792023, 202913604079687311403, 487300670404803166207)])
    nearEightLargeSecondFartherBlock29Head1Split

theorem nearEightLargeSecondFartherBlock29Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
