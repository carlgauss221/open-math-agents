import Erdos1052Z11NearMixedSecondNearCheck119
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

theorem modularSecondNearHeads152Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads152Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads152Checked :
    squareSecondNearHeads152.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads152, List.all_cons, List.all_nil, modularSecondNearHeads152Row0Complete, modularSecondNearHeads152Row1Complete, modularSecondNearHeads152Row2Complete, modularSecondNearHeads152Row3Complete, modularSecondNearHeads152Row4Complete, modularSecondNearHeads152Row5Complete, modularSecondNearHeads152Row6Complete, modularSecondNearHeads152Row7Complete, modularSecondNearHeads152Row8Complete, modularSecondNearHeads152Row9Complete, modularSecondNearHeads152Row10Complete, modularSecondNearHeads152Row11Complete, modularSecondNearHeads152Row12Complete, modularSecondNearHeads152Row13Complete, modularSecondNearHeads152Row14Complete, modularSecondNearHeads152Row15Complete, modularSecondNearHeads152Row16Complete, modularSecondNearHeads152Row17Complete, modularSecondNearHeads152Row18Complete, modularSecondNearHeads152Row19Complete, modularSecondNearHeads152Row20Complete, modularSecondNearHeads152Row21Complete, modularSecondNearHeads152Row22Complete, modularSecondNearHeads152Row23Complete, Bool.and_self]

theorem modularSecondNearHeads153Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,891203123142730227457,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,921302829984080986111,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,935394667426513682431,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,935394667426513682431,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,942757631008264484863,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,942757631008264484863,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,1197513616878056488663,1371287748987116736511) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
