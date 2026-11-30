import Erdos1052Z11TwelvePrefixStages
import Erdos1052Z11OrderedPrefixBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelvePrefixHeadPieces

open OMA.Erdos1052Z11TenPrefixTables (Block)
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixTraversal (checkTwelveTail)
open OMA.Erdos1052Z11TwelvePrefixStages
open OMA.Erdos1052Z11OrderedPrefixBlocks (checkOrderedBlocks)
open OMA.Erdos1052Z11TwelveRoundedBounds (initialRound roundLower roundUpper)

private theorem all_intersecting_blocks_checked {lo hi : ℕ} {visit : Block → Bool} {blocks : List Block}
    (h : ∀ block ∈ blocks, block.lower ≤ hi → lo < block.upper → visit block = true) :
    checkOrderedBlocks lo hi visit blocks = true := by
  induction blocks with
  | nil => rfl
  | cons a blocks ih =>
    have hTail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hHi : hi < a.lower
    · simp only [checkOrderedBlocks, if_pos hHi]
    · rw [checkOrderedBlocks, if_neg hHi]
      by_cases hLo : a.upper ≤ lo
      · rw [if_pos hLo]
        exact hTail
      · rw [if_neg hLo, h (a) List.mem_cons_self (le_of_not_gt hHi) (lt_of_not_ge hLo), hTail]
        rfl

/-- Reassemble the first stage from checks of its separate candidate entries. -/
private theorem checked_first_stage_of_entries {stage : Stage} {later : List Stage} {I : ℕ × ℕ}
    {last : ℕ} {prior used : List ℕ} (hLater : later ≠ [])
    (h : ∀ block ∈ stage.blocks, ∀ e ∈ block.entries,
      checkTwelveTail ({stage with blocks := [{block with entries := [e]}]} :: later) I last prior used = true) :
    checkTwelveTail (stage :: later) I last prior used = true := by
  have hNotEmpty : ¬ later.isEmpty = true := by simpa using hLater
  have hNoFast (A : Prop) : ¬ (later.isEmpty = true ∧ A) := fun h => hNotEmpty h.1
  simp only [checkTwelveTail, hNoFast, if_false]
  apply all_intersecting_blocks_checked
  intro block hBlock hLo hHi
  apply List.all_eq_true.mpr
  intro e he
  have hEntry := h block hBlock e he
  simpa only [checkTwelveTail, hNoFast, if_false, checkOrderedBlocks,
    if_neg (not_lt_of_ge hLo), if_neg (not_le_of_gt hHi), List.all_cons, List.all_nil, Bool.and_true] using hEntry

/-- The same fourth-stage blocks with one candidate per block, for independent checks. -/
def fourthPieces (b : ℕ) : List Block :=
  (stageFour b).blocks.flatMap fun block => block.entries.map fun e => {block with entries := [e]}

def headPieceAt (b i j : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let piece := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  checkTwelveTail ({stageFour b with blocks := [piece]} ::
    [stageFive b,stageSix b,stageSeven b,stageEight b,stageNine b])
    (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])

theorem head_checked_of_pieces {b i : ℕ}
    (h : ∀ j < (fourthPieces b).length, headPieceAt b i j = true) : headAt b i = true := by
  unfold headAt headCheck stages
  apply checked_first_stage_of_entries (by simp)
  intro block hb e he
  have hMem : {block with entries := [e]} ∈ fourthPieces b :=
    List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hMem
  have hChecked := h j.val j.isLt
  unfold headPieceAt at hChecked
  rw [List.getElem?_eq_getElem j.isLt] at hChecked
  change checkTwelveTail ({stageFour b with blocks := [(fourthPieces b).get j]} :: _) _ _ _ _ = true at hChecked
  rw [hj] at hChecked
  exact hChecked

theorem check_piece_in_slice {b i start count : ℕ}
    (h : (List.range count).all (fun j => headPieceAt b i (start + j)) = true)
    (j : ℕ) (hLo : start ≤ j) (hHi : j < start + count) : headPieceAt b i j = true := by
  have hIndex : j - start < count := by omega
  simpa only [Nat.add_sub_of_le hLo] using List.all_eq_true.mp h (j - start) (List.mem_range.mpr hIndex)

end OMA.Erdos1052Z11TwelvePrefixHeadPieces
