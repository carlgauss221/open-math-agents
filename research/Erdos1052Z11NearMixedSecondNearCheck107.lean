import Erdos1052Z11NearMixedSecondNearCheck106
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

theorem modularSecondNearHeads138Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads138Checked :
    squareSecondNearHeads138.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads138, List.all_cons, List.all_nil, modularSecondNearHeads138Row0Complete, modularSecondNearHeads138Row1Complete, modularSecondNearHeads138Row2Complete, modularSecondNearHeads138Row3Complete, modularSecondNearHeads138Row4Complete, modularSecondNearHeads138Row5Complete, modularSecondNearHeads138Row6Complete, modularSecondNearHeads138Row7Complete, modularSecondNearHeads138Row8Complete, modularSecondNearHeads138Row9Complete, modularSecondNearHeads138Row10Complete, modularSecondNearHeads138Row11Complete, modularSecondNearHeads138Row12Complete, modularSecondNearHeads138Row13Complete, modularSecondNearHeads138Row14Complete, modularSecondNearHeads138Row15Complete, modularSecondNearHeads138Row16Complete, modularSecondNearHeads138Row17Complete, modularSecondNearHeads138Row18Complete, modularSecondNearHeads138Row19Complete, modularSecondNearHeads138Row20Complete, modularSecondNearHeads138Row21Complete, modularSecondNearHeads138Row22Complete, modularSecondNearHeads138Row23Complete, Bool.and_self]

theorem modularSecondNearHeads139Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,891203123142730227457,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,921302829984080986111,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads139Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads139Checked :
    squareSecondNearHeads139.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads139, List.all_cons, List.all_nil, modularSecondNearHeads139Row0Complete, modularSecondNearHeads139Row1Complete, modularSecondNearHeads139Row2Complete, modularSecondNearHeads139Row3Complete, modularSecondNearHeads139Row4Complete, modularSecondNearHeads139Row5Complete, modularSecondNearHeads139Row6Complete, modularSecondNearHeads139Row7Complete, modularSecondNearHeads139Row8Complete, modularSecondNearHeads139Row9Complete, modularSecondNearHeads139Row10Complete, modularSecondNearHeads139Row11Complete, modularSecondNearHeads139Row12Complete, modularSecondNearHeads139Row13Complete, modularSecondNearHeads139Row14Complete, modularSecondNearHeads139Row15Complete, modularSecondNearHeads139Row16Complete, modularSecondNearHeads139Row17Complete, modularSecondNearHeads139Row18Complete, modularSecondNearHeads139Row19Complete, modularSecondNearHeads139Row20Complete, modularSecondNearHeads139Row21Complete, modularSecondNearHeads139Row22Complete, modularSecondNearHeads139Row23Complete, Bool.and_self]

theorem modularSecondNearHeads140Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,935394667426513682431,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,935394667426513682431,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,942757631008264484863,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,942757631008264484863,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,1197513616878056488663,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,1197513616878056488663,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads140Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,1371287748987116736511,1534538522631621049663) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
