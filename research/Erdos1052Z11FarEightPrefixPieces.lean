import Erdos1052Z11FarEightPrefixTraversal
import Erdos1052Z11TwelvePrefixFifthPieces
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightPrefixPieces

open OMA.Erdos1052Z11TenPrefixTables (Block)
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11TwelvePrefixStages
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces (fourthPieces)
open OMA.Erdos1052Z11TwelvePrefixFifthPieces (fifthPieces)
open OMA.Erdos1052Z11FarEightPrefixTraversal (checkFarTwelveTail farHeadAt farHeadCheck)
open OMA.Erdos1052Z11OrderedPrefixBlocks (checkOrderedBlocks checked_intersecting_block)
open OMA.Erdos1052Z11TwelveRoundedBounds (initialRound advanceRound roundLower roundUpper)
open private allowedEntry from Erdos1052Z11TenPrefixTraversal
open private all_intersecting_blocks_checked from Erdos1052Z11TwelvePrefixHeadPieces

/-- Reassemble a nonterminal stage from checks of its separate entries after an earlier traversal. -/
private theorem checked_stage_of_entries
    {leaf : (ℕ × ℕ) → ℕ → Bool} {skip : (ℕ × ℕ) → ℕ → ℕ → Bool}
    (earlier : List Stage) {stage : Stage} {later : List Stage} {I : ℕ × ℕ}
    {last : ℕ} {prior used : List ℕ} (hLater : later ≠ [])
    (hSorted : ∀ st ∈ earlier, st.blocks.Pairwise (fun a b => a.lower ≤ b.lower))
    (h : ∀ block ∈ stage.blocks, ∀ e ∈ block.entries,
      checkFarTwelveTail leaf skip
        (earlier ++ {stage with blocks := [{block with entries := [e]}]} :: later)
        I last prior used = true) :
    checkFarTwelveTail leaf skip (earlier ++ stage :: later) I last prior used = true := by
  induction earlier generalizing I last prior used with
  | nil =>
    have hNotEmpty : ¬ later.isEmpty = true := by simpa using hLater
    have hNoFast (A : Prop) : ¬ (later.isEmpty = true ∧ A) := fun hA => hNotEmpty hA.1
    simp only [List.nil_append, checkFarTwelveTail, hNoFast, if_false]
    apply all_intersecting_blocks_checked
    intro block hBlock hLo hHi
    apply List.all_eq_true.mpr
    intro e he
    simpa only [List.nil_append, checkFarTwelveTail, hNoFast, if_false, checkOrderedBlocks,
      if_neg (not_lt_of_ge hLo), if_neg (not_le_of_gt hHi), List.all_cons, List.all_nil,
      Bool.and_true] using h block hBlock e he
  | cons first rest ih =>
    have hNoFast (st : Stage) (A : Prop) :
        ¬ ((rest ++ st :: later).isEmpty = true ∧ A) := by simp
    rw [List.cons_append, checkFarTwelveTail]
    simp only [hNoFast, if_false]
    apply all_intersecting_blocks_checked
    intro initialBlock hInitialBlock hLo hHi
    apply List.all_eq_true.mpr
    intro initialEntry hInitialEntry
    by_cases hGuard :
        max last (roundLower I) < initialEntry.value ∧
          initialEntry.value ≤ roundUpper I (first.remaining + 1) first.cap ∧
          allowedEntry prior used initialEntry
    · rw [if_pos hGuard]
      apply ih (fun st hMem => hSorted st (List.mem_cons_of_mem _ hMem))
      intro block hBlock e he
      have hCheck := h block hBlock e he
      rw [List.cons_append, checkFarTwelveTail] at hCheck
      simp only [hNoFast, if_false] at hCheck
      have hBlockCheck := checked_intersecting_block (hSorted first List.mem_cons_self)
        hCheck hInitialBlock hLo hHi
      have hEntryCheck := List.all_eq_true.mp hBlockCheck initialEntry hInitialEntry
      rwa [if_pos hGuard] at hEntryCheck
    · rw [if_neg hGuard]

/-- Restrict the fourth stage to one catalog entry. -/
def farHeadPieceAt (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (b i j : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let piece := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  checkFarTwelveTail leaf skip ({stageFour b with blocks := [piece]} ::
    [stageFive b,stageSix b,stageSeven b,stageEight b,stageNine b])
    (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])

theorem far_head_checked_of_pieces {leaf : (ℕ × ℕ) → ℕ → Bool}
    {skip : (ℕ × ℕ) → ℕ → ℕ → Bool} {b i : ℕ}
    (h : ∀ j < (fourthPieces b).length, farHeadPieceAt leaf skip b i j = true) :
    farHeadAt leaf skip b i = true := by
  unfold farHeadAt farHeadCheck stages
  apply checked_stage_of_entries [] (by simp) (by simp)
  intro block hb e he
  have hMem : {block with entries := [e]} ∈ fourthPieces b :=
    List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hMem
  have hChecked := h j.val j.isLt
  unfold farHeadPieceAt at hChecked
  rw [List.getElem?_eq_getElem j.isLt] at hChecked
  change checkFarTwelveTail leaf skip ({stageFour b with blocks := [(fourthPieces b).get j]} :: _)
    _ _ _ _ = true at hChecked
  rw [hj] at hChecked
  exact hChecked

/-- Restrict both the fourth and fifth stages to one catalog entry each. -/
def farHeadFifthPieceAt (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (b i j k : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let fourth := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  let fifth := (fifthPieces b)[k]?.getD ⟨0, 0, []⟩
  checkFarTwelveTail leaf skip ({stageFour b with blocks := [fourth]} ::
    {stageFive b with blocks := [fifth]} :: [stageSix b,stageSeven b,stageEight b,stageNine b])
    (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])

theorem far_fourth_piece_checked_of_fifth_pieces {leaf : (ℕ × ℕ) → ℕ → Bool}
    {skip : (ℕ × ℕ) → ℕ → ℕ → Bool} {b i j : ℕ}
    (h : ∀ k < (fifthPieces b).length, farHeadFifthPieceAt leaf skip b i j k = true) :
    farHeadPieceAt leaf skip b i j = true := by
  unfold farHeadPieceAt
  apply checked_stage_of_entries [_] (by simp) (by simp)
  intro block hb e he
  have hMem : {block with entries := [e]} ∈ fifthPieces b :=
    List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hMem
  have hChecked := h k.val k.isLt
  unfold farHeadFifthPieceAt at hChecked
  rw [List.getElem?_eq_getElem k.isLt] at hChecked
  change checkFarTwelveTail leaf skip
    (_ :: {stageFive b with blocks := [(fifthPieces b).get k]} :: _) _ _ _ _ = true at hChecked
  rw [hk] at hChecked
  exact hChecked

theorem checked_index_in_slice {check : ℕ → Bool} {start len : ℕ}
    (h : (List.range len).all (fun j => check (start + j)) = true)
    (i : ℕ) (hLo : start ≤ i) (hHi : i < start + len) : check i = true := by
  have hIndex : i - start < len := by omega
  simpa only [Nat.add_sub_of_le hLo] using List.all_eq_true.mp h (i - start) (List.mem_range.mpr hIndex)

#print axioms far_head_checked_of_pieces
#print axioms far_fourth_piece_checked_of_fifth_pieces

end OMA.Erdos1052Z11FarEightPrefixPieces
