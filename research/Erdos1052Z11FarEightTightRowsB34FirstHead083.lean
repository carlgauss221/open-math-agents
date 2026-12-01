import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead083Fourth00
import Erdos1052Z11FarEightTightRowsB34FirstHead083Fourth01
import Erdos1052Z11FarEightTightRowsB34FirstHead083Fourth02
import Erdos1052Z11FarEightTightRowsB34FirstHead083Fourth03

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 83 = true := by
  apply far_eight_tight_window_head_of_fourths_at
  intro j hj
  change j < 32 at hj
  by_cases h0 : j < 1
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 83) far_eight_tight_first_head083fourth00
      j (by omega) (by omega)
  by_cases h1 : j < 2
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 83) far_eight_tight_first_head083fourth01
      j (by omega) (by omega)
  by_cases h2 : j < 3
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 83) far_eight_tight_first_head083fourth02
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 83) far_eight_tight_first_head083fourth03
    j (by omega) (by omega)

theorem far_eight_tight_first_head083 :
    (List.range 1).all (fun j => farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 (83 + j)) = true := by
  change (farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 83 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
