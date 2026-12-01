import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth00
import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth34
import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth36
import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth38
import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth40

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 14 1 = true := by
  apply far_eight_tight_window_fourth_of_fifths_at
  intro j hj
  change j < 71 at hj
  by_cases h0 : j < 34
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth00
      j (by omega) (by omega)
  by_cases h34 : j < 36
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth34
      j (by omega) (by omega)
  by_cases h36 : j < 38
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth36
      j (by omega) (by omega)
  by_cases h38 : j < 40
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth38
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth40
    j (by omega) (by omega)

theorem far_eight_tight_first_head014fourth01 :
    (List.range 1).all (fun j => farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 14 (1 + j)) = true := by
  change (farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 14 1 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
