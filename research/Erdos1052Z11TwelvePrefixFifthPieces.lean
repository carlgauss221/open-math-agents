import Erdos1052Z11TwelvePrefixHeadPieces
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelvePrefixFifthPieces

open OMA.Erdos1052Z11TenPrefixTables (Block)
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixTraversal (checkTwelveTail)
open OMA.Erdos1052Z11TwelvePrefixStages
open OMA.Erdos1052Z11TwelvePrefixHeadPieces (headPieceAt fourthPieces)
open OMA.Erdos1052Z11OrderedPrefixBlocks (checked_intersecting_block)
open OMA.Erdos1052Z11TwelveRoundedBounds (initialRound roundLower roundUpper)
open private allowedEntry from Erdos1052Z11TenPrefixTraversal
open private all_intersecting_blocks_checked checked_first_stage_of_entries from Erdos1052Z11TwelvePrefixHeadPieces

private theorem checked_second_stage_of_entries {first second : Stage} {later : List Stage} {I : ℕ × ℕ}
    {last : ℕ} {prior used : List ℕ} (hLater : later ≠ [])
    (hSorted : first.blocks.Pairwise (fun a b => a.lower ≤ b.lower))
    (h : ∀ block ∈ second.blocks, ∀ e ∈ block.entries,
      checkTwelveTail (first :: {second with blocks := [{block with entries := [e]}]} :: later) I last prior used = true) :
    checkTwelveTail (first :: second :: later) I last prior used = true := by
  rw [checkTwelveTail]
  simp only [List.isEmpty_cons, Bool.false_eq_true, false_and, if_false]
  apply all_intersecting_blocks_checked
  intro firstBlock hFirstBlock hLower hUpper
  apply List.all_eq_true.mpr
  intro firstEntry hFirstEntry
  by_cases hGuard :
      max last (roundLower I) < firstEntry.value ∧
        firstEntry.value ≤ roundUpper I (first.remaining + 1) first.cap ∧ allowedEntry prior used firstEntry
  · rw [if_pos hGuard]
    apply checked_first_stage_of_entries hLater
    intro nextBlock hNextBlock nextEntry hNextEntry
    have hCheck := h nextBlock hNextBlock nextEntry hNextEntry
    rw [checkTwelveTail] at hCheck
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_and, if_false] at hCheck
    have hBlockCheck := checked_intersecting_block hSorted hCheck hFirstBlock hLower hUpper
    have hEntryCheck := List.all_eq_true.mp hBlockCheck firstEntry hFirstEntry
    rwa [if_pos hGuard] at hEntryCheck
  · rw [if_neg hGuard]

/-- Split a fifth-stage block into checks of its individual candidates. -/
def fifthPieces (b : ℕ) : List Block :=
  (stageFive b).blocks.flatMap fun block => block.entries.map fun e => {block with entries := [e]}

def headFifthPieceAt (b i j k : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let fourth := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  let fifth := (fifthPieces b)[k]?.getD ⟨0, 0, []⟩
  checkTwelveTail ({stageFour b with blocks := [fourth]} :: {stageFive b with blocks := [fifth]} ::
    [stageSix b,stageSeven b,stageEight b,stageNine b])
    (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])

theorem fourth_piece_checked_of_fifth_pieces {b i j : ℕ}
    (h : ∀ k < (fifthPieces b).length, headFifthPieceAt b i j k = true) : headPieceAt b i j = true := by
  unfold headPieceAt
  apply checked_second_stage_of_entries (by simp) (by simp)
  intro block hb e he
  have hMem : {block with entries := [e]} ∈ fifthPieces b :=
    List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hMem
  have hChecked := h k.val k.isLt
  unfold headFifthPieceAt at hChecked
  rw [List.getElem?_eq_getElem k.isLt] at hChecked
  change checkTwelveTail (_ :: {stageFive b with blocks := [(fifthPieces b).get k]} :: _) _ _ _ _ = true at hChecked
  rw [hk] at hChecked
  exact hChecked

theorem check_fifth_piece_in_slice {b i j start count : ℕ}
    (h : (List.range count).all (fun k => headFifthPieceAt b i j (start + k)) = true)
    (k : ℕ) (hLo : start ≤ k) (hHi : k < start + count) : headFifthPieceAt b i j k = true := by
  have hIndex : k - start < count := by omega
  simpa only [Nat.add_sub_of_le hLo] using List.all_eq_true.mp h (k - start) (List.mem_range.mpr hIndex)

end OMA.Erdos1052Z11TwelvePrefixFifthPieces
