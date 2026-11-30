import Erdos1052Z11NearMixedSecondNearCheck094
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

theorem modularSecondNearHeads125Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,891203123142730227457,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,921302829984080986111,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads125Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (222800780807521697791,935394667426513682431,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads125Checked :
    squareSecondNearHeads125.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads125, List.all_cons, List.all_nil, modularSecondNearHeads125Row0Complete, modularSecondNearHeads125Row1Complete, modularSecondNearHeads125Row2Complete, modularSecondNearHeads125Row3Complete, modularSecondNearHeads125Row4Complete, modularSecondNearHeads125Row5Complete, modularSecondNearHeads125Row6Complete, modularSecondNearHeads125Row7Complete, modularSecondNearHeads125Row8Complete, modularSecondNearHeads125Row9Complete, modularSecondNearHeads125Row10Complete, modularSecondNearHeads125Row11Complete, modularSecondNearHeads125Row12Complete, modularSecondNearHeads125Row13Complete, modularSecondNearHeads125Row14Complete, modularSecondNearHeads125Row15Complete, modularSecondNearHeads125Row16Complete, modularSecondNearHeads125Row17Complete, modularSecondNearHeads125Row18Complete, modularSecondNearHeads125Row19Complete, modularSecondNearHeads125Row20Complete, modularSecondNearHeads125Row21Complete, modularSecondNearHeads125Row22Complete, modularSecondNearHeads125Row23Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
