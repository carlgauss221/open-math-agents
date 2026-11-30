import Erdos1052Z11NearMixedSecondNearCheck076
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

theorem modularSecondNearHeads107Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads107Checked :
    squareSecondNearHeads107.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads107, List.all_cons, List.all_nil, modularSecondNearHeads107Row0Complete, modularSecondNearHeads107Row1Complete, Bool.and_self]

theorem modularSecondNearHeads108Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads108Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,383634630657928331263,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads108Checked :
    squareSecondNearHeads108.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads108, List.all_cons, List.all_nil, modularSecondNearHeads108Row0Complete, modularSecondNearHeads108Row1Complete, modularSecondNearHeads108Row2Complete, modularSecondNearHeads108Row3Complete, modularSecondNearHeads108Row4Complete, modularSecondNearHeads108Row5Complete, modularSecondNearHeads108Row6Complete, modularSecondNearHeads108Row7Complete, modularSecondNearHeads108Row8Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
