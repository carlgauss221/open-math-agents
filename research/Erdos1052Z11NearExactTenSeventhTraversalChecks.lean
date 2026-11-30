import Erdos1052Z11NearExactTenSeventhTraversalFirstNear
import Erdos1052Z11NearExactTenSeventhTraversalFirstFarther
import Erdos1052Z11NearExactTenSeventhTraversalSecondNear
import Erdos1052Z11NearExactTenSeventhTraversalSecondFarther

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

theorem seventh_traversal_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (row : PairTraversalRow) (hRow : row ∈ pairTraversalRows b c) : pairRowChecked b c row := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hRow
  rw [← hi]
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact seventh_first_near_row i
  · exact seventh_first_farther_row i
  · exact seventh_second_near_row i
  · exact seventh_second_farther_row i

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
