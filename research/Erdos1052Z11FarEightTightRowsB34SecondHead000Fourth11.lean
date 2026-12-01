import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth11Fifth00
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth11Fifth40
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth11Fifth41
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth11Fifth42
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth11Fifth43
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth11Fifth46

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 0 11 = true := by
  apply far_eight_tight_window_fourth_of_fifths_at
  intro j hj
  change j < 65 at hj
  by_cases h0 : j < 40
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 0 11) far_eight_tight_second_head000fourth11fifth00
      j (by omega) (by omega)
  by_cases h40 : j < 41
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 0 11) far_eight_tight_second_head000fourth11fifth40
      j (by omega) (by omega)
  by_cases h41 : j < 42
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 0 11) far_eight_tight_second_head000fourth11fifth41
      j (by omega) (by omega)
  by_cases h42 : j < 43
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 0 11) far_eight_tight_second_head000fourth11fifth42
      j (by omega) (by omega)
  by_cases h43 : j < 46
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 0 11) far_eight_tight_second_head000fourth11fifth43
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 0 11) far_eight_tight_second_head000fourth11fifth46
    j (by omega) (by omega)

theorem far_eight_tight_second_head000fourth11 :
    (List.range 1).all (fun j => farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 0 (11 + j)) = true := by
  change (farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 0 11 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
