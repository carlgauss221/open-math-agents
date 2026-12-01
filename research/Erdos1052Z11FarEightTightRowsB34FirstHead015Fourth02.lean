import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth00
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth06
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth07
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth09
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth10
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth11
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth12
import Erdos1052Z11FarEightTightRowsB34FirstHead015Fourth02Fifth14

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 15 2 = true := by
  apply far_eight_tight_window_fourth_of_fifths_at
  intro j hj
  change j < 71 at hj
  by_cases h0 : j < 6
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth00
      j (by omega) (by omega)
  by_cases h6 : j < 7
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth06
      j (by omega) (by omega)
  by_cases h7 : j < 9
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth07
      j (by omega) (by omega)
  by_cases h9 : j < 10
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth09
      j (by omega) (by omega)
  by_cases h10 : j < 11
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth10
      j (by omega) (by omega)
  by_cases h11 : j < 12
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth11
      j (by omega) (by omega)
  by_cases h12 : j < 14
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth12
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 15 2) far_eight_tight_first_head015fourth02fifth14
    j (by omega) (by omega)

theorem far_eight_tight_first_head015fourth02 :
    (List.range 1).all (fun j => farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 15 (2 + j)) = true := by
  change (farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 15 2 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
