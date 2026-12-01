import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth12Slice1Slice1
import Erdos1052Z11FarEightTightRowsB34SecondHead000Fourth12Slice1Slice2
import Erdos1052Z11FarEightPrefixWindowAt

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_second_head000fourth12_left :
    (List.range 8).all (fun i => farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 0 (12 + i)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hLen := List.mem_range.mp hi
  by_cases h : 12 + i < 16
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 0) far_eight_tight_second_head000fourth12_left_left _ (by omega) (by omega)
  · exact checked_index_in_slice (check := farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 0) far_eight_tight_second_head000fourth12_left_right _ (by omega) (by omega)

end OMA.Erdos1052Z11FarEightTightRowsB34
