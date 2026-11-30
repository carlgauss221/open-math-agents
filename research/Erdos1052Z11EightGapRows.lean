import Erdos1052Z11EightGapRowsFirst
import Erdos1052Z11EightGapRowsSecond

namespace OMA.Erdos1052Z11EightGapRows

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11TenPrefixHeads (tenPrefixHeads)
open OMA.Erdos1052Z11EightGapTraversal (headGapCheck)

/-- Every feasible head has the finite certificate for the compact gap. -/
theorem checked_gap_head {b : ℕ} (hb : b ∈ partners)
    (i : Fin (tenPrefixHeads b).length) : headGapCheck b ((tenPrefixHeads b).get i) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact first_gap_checked i
  · exact second_gap_checked i

end OMA.Erdos1052Z11EightGapRows
