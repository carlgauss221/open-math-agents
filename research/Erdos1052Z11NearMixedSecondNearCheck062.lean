import Erdos1052Z11NearMixedSecondNearCheck061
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

theorem modularSecondNearHeads94Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,574669824898593973831) = true := by
  decide +kernel

theorem modularSecondNearHeads94Checked :
    squareSecondNearHeads94.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads94, List.all_cons, List.all_nil, modularSecondNearHeads94Row0Complete, modularSecondNearHeads94Row1Complete, modularSecondNearHeads94Row2Complete, modularSecondNearHeads94Row3Complete, modularSecondNearHeads94Row4Complete, modularSecondNearHeads94Row5Complete, modularSecondNearHeads94Row6Complete, modularSecondNearHeads94Row7Complete, Bool.and_self]

theorem modularSecondNearHeads95Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,342821937246779184127,648147725985517666303])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,648147725985517666303)) = true := by
  decide +kernel

theorem modularSecondNearHeads95Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,342821937246779184127,648147725985517666303])).drop 1).take 1).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
