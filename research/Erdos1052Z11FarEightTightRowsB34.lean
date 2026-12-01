import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHeads
import Erdos1052Z11FarEightTightRowsB34SecondHeads

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem checked_far_eight_tight_head_b34 {b : ℕ} (hb : b ∈ partners)
    (i : Fin (twelvePrefixHeads b).length) : farEightTightWindowHeadAtB (10 ^ 34) b i.val = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact far_eight_tight_first_heads i
  · exact far_eight_tight_second_heads i

#print axioms checked_far_eight_tight_head_b34

end OMA.Erdos1052Z11FarEightTightRowsB34
