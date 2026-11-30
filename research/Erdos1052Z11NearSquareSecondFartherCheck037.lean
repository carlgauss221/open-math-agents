import Erdos1052Z11NearSquareSecondFartherCheck036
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

theorem squareSecondFartherHeads29Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,487300670404803166207) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,1197513616878056488663) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,1371287748987116736511) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,1534538522631621049663) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Row11Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,202913604079687311403,1684930904856882839551) = true := by
  decide +kernel

theorem squareSecondFartherHeads29Checked :
    squareSecondFartherHeads29.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads29, List.all_cons, List.all_nil, squareSecondFartherHeads29Row0Complete, squareSecondFartherHeads29Row1Complete, squareSecondFartherHeads29Row2Complete, squareSecondFartherHeads29Row3Complete, squareSecondFartherHeads29Row4Complete, squareSecondFartherHeads29Row5Complete, squareSecondFartherHeads29Row6Complete, squareSecondFartherHeads29Row7Complete, squareSecondFartherHeads29Row8Complete, squareSecondFartherHeads29Row9Complete, squareSecondFartherHeads29Row10Complete, squareSecondFartherHeads29Row11Complete, Bool.and_self]

theorem squareSecondFartherHeads30Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 (nearPrefixProducts 57541523968855453 40509232342592651263 [70243201813508792023,222800780807521697791,342821937246779184127])).drop 0).take 2).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (70243201813508792023,222800780807521697791,342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
