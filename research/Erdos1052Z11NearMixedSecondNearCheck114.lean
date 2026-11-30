import Erdos1052Z11NearMixedSecondNearCheck113
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareSecondNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem modularSecondNearHeads145Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,648147725985517666303,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads145Checked :
    squareSecondNearHeads145.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads145, List.all_cons, List.all_nil, modularSecondNearHeads145Row0Complete, modularSecondNearHeads145Row1Complete, modularSecondNearHeads145Row2Complete, modularSecondNearHeads145Row3Complete, modularSecondNearHeads145Row4Complete, modularSecondNearHeads145Row5Complete, modularSecondNearHeads145Row6Complete, modularSecondNearHeads145Row7Complete, modularSecondNearHeads145Row8Complete, modularSecondNearHeads145Row9Complete, modularSecondNearHeads145Row10Complete, modularSecondNearHeads145Row11Complete, modularSecondNearHeads145Row12Complete, modularSecondNearHeads145Row13Complete, modularSecondNearHeads145Row14Complete, modularSecondNearHeads145Row15Complete, modularSecondNearHeads145Row16Complete, modularSecondNearHeads145Row17Complete, modularSecondNearHeads145Row18Complete, modularSecondNearHeads145Row19Complete, modularSecondNearHeads145Row20Complete, modularSecondNearHeads145Row21Complete, Bool.and_self]

theorem modularSecondNearHeads146Checked :
    squareSecondNearHeads146.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem modularSecondNearHeads147Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,1197513616878056488663,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads147Row1Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 (nearPrefixProducts 57541523968855453 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207])).drop 0).take 4).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (383634630657928331263,421232720687428272127,487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
