import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth00
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth04
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth05
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth06
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth07
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth08
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth10
import Erdos1052Z11FarEightTightRowsB34FirstHead012Fourth11

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 12 = true := by
  apply far_eight_tight_window_head_of_fourths_at
  intro j hj
  change j < 32 at hj
  by_cases h0 : j < 4
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth00
      j (by omega) (by omega)
  by_cases h4 : j < 5
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth04
      j (by omega) (by omega)
  by_cases h5 : j < 6
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth05
      j (by omega) (by omega)
  by_cases h6 : j < 7
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth06
      j (by omega) (by omega)
  by_cases h7 : j < 8
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth07
      j (by omega) (by omega)
  by_cases h8 : j < 10
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth08
      j (by omega) (by omega)
  by_cases h10 : j < 11
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth10
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 12) far_eight_tight_first_head012fourth11
    j (by omega) (by omega)

theorem far_eight_tight_first_head012 :
    (List.range 1).all (fun j => farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 (12 + j)) = true := by
  change (farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 12 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
