import Erdos1052Z11NearOneParentPrimeSeedRowsData

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheckWithFuel)

/-- Check the selected interval of active parents for a fixed multiplier. -/
def zeroSeedRowBlock (m start count : ℕ) : Bool :=
  (((oneParentPrimeSeedActiveParents m).drop start).take count).all
    (fun p => nearPrimeSeedsCheckWithFuel 90 (m * p - 1))

/-- Check the remaining active parents after an interval. -/
def zeroSeedRowTail (m start : ℕ) : Bool :=
  ((oneParentPrimeSeedActiveParents m).drop start).all
    (fun p => nearPrimeSeedsCheckWithFuel 90 (m * p - 1))

theorem zero_seed_row_tail_of_block {m start count : ℕ}
    (hBlock : zeroSeedRowBlock m start count = true)
    (hTail : zeroSeedRowTail m (start + count) = true) :
    zeroSeedRowTail m start = true := by
  have hSplit := List.take_append_drop count ((oneParentPrimeSeedActiveParents m).drop start)
  unfold zeroSeedRowBlock at hBlock
  unfold zeroSeedRowTail at hTail ⊢
  rw [← hSplit, List.all_append, List.drop_drop, hBlock, hTail]
  rfl

theorem zero_seed_row_multiplier_of_tail {m : ℕ}
    (hTail : zeroSeedRowTail m 0 = true) :
    oneParentPrimeSeedMultiplierCheck m = true := by
  simpa only [oneParentPrimeSeedMultiplierCheck, zeroSeedRowTail, List.drop_zero] using hTail

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
