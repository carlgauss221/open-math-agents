import Erdos1052Z11FarEightPrefixWindowAt

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_second_head000fourth11fifth40sixth000_right_right_right :
    (List.range 12).all (fun i => farEightTightWindowSixthAtB (10 ^ 34) 57541523968855453 0 11 40 (82 + i)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarEightTightRowsB34
