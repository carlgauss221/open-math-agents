import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34SecondHead000
import Erdos1052Z11FarEightTightRowsB34SecondHead001
import Erdos1052Z11FarEightTightRowsB34SecondHead002
import Erdos1052Z11FarEightTightRowsB34SecondHead003
import Erdos1052Z11FarEightTightRowsB34SecondHead010
import Erdos1052Z11FarEightTightRowsB34SecondHead011
import Erdos1052Z11FarEightTightRowsB34SecondHead012
import Erdos1052Z11FarEightTightRowsB34SecondHead013
import Erdos1052Z11FarEightTightRowsB34SecondHead019
import Erdos1052Z11FarEightTightRowsB34SecondHead020
import Erdos1052Z11FarEightTightRowsB34SecondHead021
import Erdos1052Z11FarEightTightRowsB34SecondHead027
import Erdos1052Z11FarEightTightRowsB34SecondHead044
import Erdos1052Z11FarEightTightRowsB34SecondHead045
import Erdos1052Z11FarEightTightRowsB34SecondHead062
import Erdos1052Z11FarEightTightRowsB34SecondHead063
import Erdos1052Z11FarEightTightRowsB34SecondHead064
import Erdos1052Z11FarEightTightRowsB34SecondHead100

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_second_heads (i : Fin (twelvePrefixHeads 57541523968855453).length) :
    farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453 i.val = true := by
  have hi := i.isLt
  change i.val < 105 at hi
  by_cases h0 : i.val < 1
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head000
      i.val (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head001
      i.val (by omega) (by omega)
  by_cases h2 : i.val < 3
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head002
      i.val (by omega) (by omega)
  by_cases h3 : i.val < 10
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head003
      i.val (by omega) (by omega)
  by_cases h10 : i.val < 11
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head010
      i.val (by omega) (by omega)
  by_cases h11 : i.val < 12
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head011
      i.val (by omega) (by omega)
  by_cases h12 : i.val < 13
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head012
      i.val (by omega) (by omega)
  by_cases h13 : i.val < 19
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head013
      i.val (by omega) (by omega)
  by_cases h19 : i.val < 20
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head019
      i.val (by omega) (by omega)
  by_cases h20 : i.val < 21
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head020
      i.val (by omega) (by omega)
  by_cases h21 : i.val < 27
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head021
      i.val (by omega) (by omega)
  by_cases h27 : i.val < 44
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head027
      i.val (by omega) (by omega)
  by_cases h44 : i.val < 45
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head044
      i.val (by omega) (by omega)
  by_cases h45 : i.val < 62
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head045
      i.val (by omega) (by omega)
  by_cases h62 : i.val < 63
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head062
      i.val (by omega) (by omega)
  by_cases h63 : i.val < 64
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head063
      i.val (by omega) (by omega)
  by_cases h64 : i.val < 100
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head064
      i.val (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523968855453) far_eight_tight_second_head100
    i.val (by omega) (by omega)

end OMA.Erdos1052Z11FarEightTightRowsB34
