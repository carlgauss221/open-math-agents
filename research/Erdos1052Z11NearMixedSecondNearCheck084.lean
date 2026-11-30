import Erdos1052Z11NearMixedSecondNearCheck083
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

theorem modularSecondNearHeads114Row1Fourth1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,421232720687428272127,942757631008264484863])).drop 3).take 7).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,942757631008264484863)) = true := by
  decide +kernel

theorem modularSecondNearHeads114Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,942757631008264484863) = true := by
  unfold thresholdHeadCheck
  change ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,421232720687428272127,942757631008264484863])).drop 0).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,942757631008264484863)) = true
  refine all_of_parent_slice modularSecondNearHeads114Row1Fourth0 ?_
  change ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,421232720687428272127,942757631008264484863])).drop 3).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,942757631008264484863)) = true
  refine all_of_parent_slice modularSecondNearHeads114Row1Fourth1 ?_
  change ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,421232720687428272127,942757631008264484863])).drop 10).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,942757631008264484863)) = true
  decide +kernel

theorem modularSecondNearHeads114Checked :
    squareSecondNearHeads114.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads114, List.all_cons, List.all_nil, modularSecondNearHeads114Row0Complete, modularSecondNearHeads114Row1Complete, Bool.and_self]

theorem modularSecondNearHeads115Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads115Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,421232720687428272127,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads115Checked :
    squareSecondNearHeads115.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads115, List.all_cons, List.all_nil, modularSecondNearHeads115Row0Complete, modularSecondNearHeads115Row1Complete, modularSecondNearHeads115Row2Complete, modularSecondNearHeads115Row3Complete, modularSecondNearHeads115Row4Complete, modularSecondNearHeads115Row5Complete, modularSecondNearHeads115Row6Complete, modularSecondNearHeads115Row7Complete, modularSecondNearHeads115Row8Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
