import Erdos1052Z11NearMixedSecondNearCheck066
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

theorem modularSecondNearHeads99Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads99Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,342821937246779184127,4380161736887551497871) = true := by
  decide +kernel

theorem modularSecondNearHeads99Checked :
    squareSecondNearHeads99.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads99, List.all_cons, List.all_nil, modularSecondNearHeads99Row0Complete, modularSecondNearHeads99Row1Complete, modularSecondNearHeads99Row2Complete, modularSecondNearHeads99Row3Complete, modularSecondNearHeads99Row4Complete, modularSecondNearHeads99Row5Complete, modularSecondNearHeads99Row6Complete, modularSecondNearHeads99Row7Complete, modularSecondNearHeads99Row8Complete, modularSecondNearHeads99Row9Complete, Bool.and_self]

theorem modularSecondNearHeads100Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,383634630657928331263,487300670404803166207])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
