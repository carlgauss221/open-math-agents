import Erdos1052Z11NearExactTwelveSeventhCoreSieve

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def upperRowOK (b c d : ℕ) : Bool :=
  (upperCoreSievedRow d).all fun x => decide (x ∈ upperCoreList b c)

def upperRowGroup (b c start count : ℕ) : Bool :=
  (((upperMultiplierList b c).drop start).take count).all (upperRowOK b c)

theorem upper_row_of_group {b c start count i : ℕ}
    (hGroup : upperRowGroup b c start count = true)
    (hi : i < (upperMultiplierList b c).length)
    (hLo : start ≤ i) (hHi : i < start + count) :
    upperRowOK b c (upperMultiplierList b c)[i] = true := by
  apply List.all_eq_true.mp hGroup
  apply List.mem_iff_getElem.mpr
  have hIndex : i - start < (((upperMultiplierList b c).drop start).take count).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i - start, hIndex, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hLo]

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
