import Erdos1052Z11NearSquareSecondFartherCheck027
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

theorem squareSecondFartherHeads22Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,1994594657339799240703) = true := by
  decide +kernel

theorem squareSecondFartherHeads22Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,2721148123422585257983) = true := by
  decide +kernel

theorem squareSecondFartherHeads22Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,3011361496229313396223) = true := by
  decide +kernel

theorem squareSecondFartherHeads22Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,4380161736887551497871) = true := by
  decide +kernel

theorem squareSecondFartherHeads22Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,4633559988187553595391) = true := by
  decide +kernel

theorem squareSecondFartherHeads22Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,5185181805469602894847) = true := by
  decide +kernel

theorem squareSecondFartherHeads22Checked :
    squareSecondFartherHeads22.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads22, List.all_cons, List.all_nil, squareSecondFartherHeads22Row0Complete, squareSecondFartherHeads22Row1Complete, squareSecondFartherHeads22Row2Complete, squareSecondFartherHeads22Row3Complete, squareSecondFartherHeads22Row4Complete, squareSecondFartherHeads22Row5Complete, squareSecondFartherHeads22Row6Complete, Bool.and_self]

theorem squareSecondFartherHeads23Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 (nearPrefixProducts 57541523968855453 40509232342592651263 [70243201813508792023,177917354031751407391,342821937246779184127])).drop 0).take 2).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (70243201813508792023,177917354031751407391,342821937246779184127)) = true := by
  decide +kernel

theorem squareSecondFartherHeads23Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 (nearPrefixProducts 57541523968855453 40509232342592651263 [70243201813508792023,177917354031751407391,342821937246779184127])).drop 2).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (70243201813508792023,177917354031751407391,342821937246779184127)) = true := by
  decide +kernel

theorem squareSecondFartherHeads23Row0Fourth2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 (nearPrefixProducts 57541523968855453 40509232342592651263 [70243201813508792023,177917354031751407391,342821937246779184127])).drop 3).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (70243201813508792023,177917354031751407391,342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
