import Erdos1052Z11TenPrefixTablesData

namespace OMA.Erdos1052Z11OrderedPrefixBlocks

open OMA.Erdos1052Z11TenPrefixTables (Block)

/-- In lower-endpoint order, the first block beyond the upper cutoff ends the scan. -/
def checkOrderedBlocks (lo hi : ℕ) (visit : Block → Bool) : List Block → Bool
  | [] => true
  | block :: later =>
    if hi < block.lower then true
    else if block.upper ≤ lo then checkOrderedBlocks lo hi visit later
    else visit block && checkOrderedBlocks lo hi visit later

theorem checked_intersecting_block {lo hi : ℕ} {visit : Block → Bool} {blocks : List Block}
    (hSorted : blocks.Pairwise (fun a b => a.lower ≤ b.lower))
    (hCheck : checkOrderedBlocks lo hi visit blocks = true)
    {block : Block} (hMem : block ∈ blocks) (hLower : block.lower ≤ hi) (hUpper : lo < block.upper) :
    visit block = true := by
  induction blocks with
  | nil => simp at hMem
  | cons first later ih =>
    obtain ⟨hLeast, hSorted⟩ := List.pairwise_cons.mp hSorted
    rcases List.mem_cons.mp hMem with rfl | hLater
    · rw [checkOrderedBlocks, if_neg (not_lt_of_ge hLower), if_neg (not_le_of_gt hUpper), Bool.and_eq_true] at hCheck
      exact hCheck.1
    · have hFirst : first.lower ≤ hi := (hLeast block hLater).trans hLower
      rw [checkOrderedBlocks, if_neg (not_lt_of_ge hFirst)] at hCheck
      split at hCheck
      · exact ih hSorted hCheck hLater
      · rw [Bool.and_eq_true] at hCheck
        exact ih hSorted hCheck.2 hLater

end OMA.Erdos1052Z11OrderedPrefixBlocks
