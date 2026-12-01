import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth00
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth01
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth02
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth03
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth04
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth05
import Erdos1052Z11FarEightTightRowsB34SecondHead001Fourth06

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453 1 = true := by
  apply far_eight_tight_window_head_of_fourths_at
  intro j hj
  change j < 29 at hj
  by_cases h0 : j < 1
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth00
      j (by omega) (by omega)
  by_cases h1 : j < 2
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth01
      j (by omega) (by omega)
  by_cases h2 : j < 3
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth02
      j (by omega) (by omega)
  by_cases h3 : j < 4
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth03
      j (by omega) (by omega)
  by_cases h4 : j < 5
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth04
      j (by omega) (by omega)
  by_cases h5 : j < 6
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth05
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 1) far_eight_tight_second_head001fourth06
    j (by omega) (by omega)

theorem far_eight_tight_second_head001 :
    (List.range 1).all (fun j => farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453 (1 + j)) = true := by
  change (farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453 1 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
