import Erdos1052Z11NearSquareSecondFartherCheck008
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareSecondFartherHeads7Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,222800780807521697791,648147725985517666303])).drop 4).take 8).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,648147725985517666303)) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,648147725985517666303) = true := by
  unfold squareHeadCheck
  change ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,222800780807521697791,648147725985517666303])).drop 0).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,648147725985517666303)) = true
  refine all_of_parent_slice squareSecondFartherHeads7Row0Fourth0 ?_
  change ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,222800780807521697791,648147725985517666303])).drop 4).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,648147725985517666303)) = true
  refine all_of_parent_slice squareSecondFartherHeads7Row0Fourth1 ?_
  change ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,222800780807521697791,648147725985517666303])).drop 12).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,648147725985517666303)) = true
  decide +kernel

theorem squareSecondFartherHeads7Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,1371287748987116736511) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,1534538522631621049663) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,1545350439897193424527) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,1684930904856882839551) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,1729323243444820508671) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,222800780807521697791,1994594657339799240703) = true := by
  decide +kernel

theorem squareSecondFartherHeads7Checked :
    squareSecondFartherHeads7.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads7, List.all_cons, List.all_nil, squareSecondFartherHeads7Row0Complete, squareSecondFartherHeads7Row1Complete, squareSecondFartherHeads7Row2Complete, squareSecondFartherHeads7Row3Complete, squareSecondFartherHeads7Row4Complete, squareSecondFartherHeads7Row5Complete, squareSecondFartherHeads7Row6Complete, squareSecondFartherHeads7Row7Complete, squareSecondFartherHeads7Row8Complete, squareSecondFartherHeads7Row9Complete, squareSecondFartherHeads7Row10Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
