import Erdos1052Z11NearExactTenSeventhWindowExclusion
import Erdos1052Z11NearExactTenSeventhExceptionData

namespace OMA.Erdos1052Z11NearExactTenSeventhWindowChecks

open OMA.Erdos1052Z11NearExactTenSeventhThresholds
  (SeventhCutoffRow SeventhExceptionBlock exceptionBlocks)
open OMA.Erdos1052Z11NearExactTenSeventhWindowExclusion (seventhWindowEmpty)

def seventhRowWindowCheck (b c : ℕ) (row : SeventhCutoffRow) : Bool :=
  seventhWindowEmpty b c row.p row.q row.r row.s row.t row.gap
    (max row.t row.floor) row.critical

def seventhBlockWindowCheck (b c : ℕ) (block : SeventhExceptionBlock) : Bool :=
  block.rows.all (seventhRowWindowCheck b c)

def seventhWindowGroupCheck (b c start count : ℕ) : Bool :=
  (((exceptionBlocks b c).drop start).take count).all (seventhBlockWindowCheck b c)

/-- Access the check for a block in a verified group. -/
theorem block_checked_of_group {b c start count i : ℕ}
    (hGroup : seventhWindowGroupCheck b c start count = true)
    (hi : i < (exceptionBlocks b c).length)
    (hLo : start ≤ i) (hHi : i < start + count) :
    seventhBlockWindowCheck b c (exceptionBlocks b c)[i] = true := by
  apply List.all_eq_true.mp hGroup
  apply List.mem_iff_getElem.mpr
  have hIndex : i - start < (((exceptionBlocks b c).drop start).take count).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i - start, hIndex, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hLo]

end OMA.Erdos1052Z11NearExactTenSeventhWindowChecks
