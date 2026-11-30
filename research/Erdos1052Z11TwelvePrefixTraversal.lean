import Erdos1052Z11TenPrefixTraversal
import Erdos1052Z11TwelveRoundedBounds
import Erdos1052Z11OrderedPrefixBlocks
import Erdos1052Z11TwelveRoundedBlockBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelvePrefixTraversal

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixTables
open OMA.Erdos1052Z11TenPrefixTraversal (Stage recorded)
open OMA.Erdos1052Z11TwelveRoundedBounds
open OMA.Erdos1052Z11OrderedPrefixBlocks (checkOrderedBlocks checked_intersecting_block)
open OMA.Erdos1052Z11TwelveRoundedBlockBound (roundedYBlockSafe rounded_y_checks_of_lower)
open private allowedEntry from Erdos1052Z11TenPrefixTraversal
open private free from Erdos1052Z11Core45FarSieveData

private theorem rounded_next_checks {I : ℕ × ℕ} {lo y : ℕ}
    (hy : 0 < y) (hLo : lo ≤ y) (hSafe : roundedYBlockSafe roundScale I.2 lo) :
    roundedChecks (advanceRound I y) y := by
  have hCeil : (advanceRound I y).2 * y ≤ I.2 * (y + 1) + y := by
    change ((I.2 * (y + 1) + y - 1) / y) * y ≤ _
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  exact rounded_y_checks_of_lower hy hLo (le_max_left _ _) hCeil hSafe

/-- Skip a block when its interval cannot contain the next prime of a feasible prior. -/
def checkTwelveTail : List Stage → (ℕ × ℕ) → ℕ → List ℕ → List ℕ → Bool
  | [], I, last, _, _ => decide (roundedChecks I last)
  | stage :: later, I, last, prior, used =>
    let lo := max last (roundLower I)
    let hi := roundUpper I (stage.remaining + 1) stage.cap
    if later.isEmpty = true ∧ roundedYBlockSafe roundScale I.2 (lo + 1) then true else
      checkOrderedBlocks lo hi (fun block =>
        if later.isEmpty = true ∧ roundedYBlockSafe roundScale I.2 (max (lo + 1) block.lower) then true else
          block.entries.all fun e =>
            if lo < e.value ∧ e.value ≤ hi ∧ allowedEntry prior used e then
              checkTwelveTail later (advanceRound I e.value) e.value (e.value :: prior) (e.factors ++ used)
            else true) stage.blocks

/-- Extract the branch for a feasible candidate, preserving the record of earlier free factors. -/
theorem take_twelve_entry {b : ℕ} {S : Finset ℕ} {R I : ℕ × ℕ} {last x d : ℕ}
    {prior used : List ℕ} {stage : Stage} {later : List Stage}
    (hCheck : checkTwelveTail (stage :: later) I last prior used = true)
    (hRound : RoundValid R I) (hDen : 0 < R.2)
    (hSorted : stage.blocks.Pairwise (fun a b => a.lower ≤ b.lower))
    (hGood : soundBlocks b stage.blocks) (hKey : (x, d) ∈ keys stage.blocks)
    (hOrder : last < x) (hCap : x ≤ stage.cap)
    (hFeasible : tenPrefixFeasible (extendProducts R x) x stage.remaining)
    (hPrior : ∀ y ∈ prior, y ∈ S ∧ y ≤ last) (hUsed : recorded b prior used)
    (hX : x ∈ S) (hSource : d = 0 ∨ d ∈ prior)
    (hDisjoint : ∀ c ∈ free b, ∀ y ∈ S, ∀ z ∈ S, c ∣ y + 1 → c ∣ z + 1 → y = z) :
    ∃ used', checkTwelveTail later (advanceRound I x) x (x :: prior) used' = true ∧
      recorded b (x :: prior) used' ∧ RoundValid (extendProducts R x) (advanceRound I x) := by
  obtain ⟨block, hBlock, e, hEntry, hValue, hSourceEq⟩ := entry_exists hKey
  obtain ⟨hLower, hUpper, hDiv⟩ := hGood block (List.mem_toFinset.mpr hBlock) e (List.mem_toFinset.mpr hEntry)
  have hx : 0 < x := (Nat.zero_le last).trans_lt hOrder
  have hLo : max last (roundLower I) < x := max_lt_iff.mpr ⟨hOrder, round_lower_lt hRound hDen hx hFeasible⟩
  have hHi : x ≤ roundUpper I (stage.remaining + 1) stage.cap :=
    le_round_upper hRound hDen hx hCap hFeasible
  have hAllowed : allowedEntry prior used e := by
    refine ⟨hSourceEq.symm ▸ hSource, ?_⟩
    intro c hc hcUsed
    obtain ⟨y, hy, hFree, hyDiv⟩ := hUsed c hcUsed
    have hxDiv := hValue ▸ (hDiv c hc).2
    have heq := hDisjoint c hFree y (hPrior y hy).1 x hX hyDiv hxDiv
    exact (not_le_of_gt hOrder) (heq ▸ (hPrior y hy).2)
  have hEntryCheck : checkTwelveTail later (advanceRound I x) x (x :: prior) (e.factors ++ used) = true := by
    by_cases hWhole : later.isEmpty = true ∧ roundedYBlockSafe roundScale I.2 (max last (roundLower I) + 1)
    · obtain ⟨hNil, hSafe⟩ := hWhole
      have hEq : later = [] := by simpa using hNil
      rw [hEq, checkTwelveTail]
      exact decide_eq_true (rounded_next_checks hx (Nat.succ_le_of_lt hLo) hSafe)
    · rw [checkTwelveTail, if_neg hWhole] at hCheck
      have hBlockLo : block.lower ≤ x := hValue ▸ hLower
      have hBlockCheck := checked_intersecting_block hSorted hCheck hBlock
        (hBlockLo.trans hHi) (hLo.trans_le (hValue ▸ hUpper))
      by_cases hFast : later.isEmpty = true ∧
          roundedYBlockSafe roundScale I.2 (max (max last (roundLower I) + 1) block.lower)
      · obtain ⟨hNil, hSafe⟩ := hFast
        have hEq : later = [] := by simpa using hNil
        rw [hEq, checkTwelveTail]
        exact decide_eq_true (rounded_next_checks hx (max_le_iff.mpr ⟨Nat.succ_le_of_lt hLo, hBlockLo⟩) hSafe)
      · rw [if_neg hFast] at hBlockCheck
        have hEntryCheck := List.all_eq_true.mp hBlockCheck e hEntry
        have hBranch : max last (roundLower I) < e.value ∧
            e.value ≤ roundUpper I (stage.remaining + 1) stage.cap ∧ allowedEntry prior used e :=
          ⟨hValue.symm ▸ hLo, hValue.symm ▸ hHi, hAllowed⟩
        rwa [if_pos hBranch, hValue] at hEntryCheck
  refine ⟨e.factors ++ used, hEntryCheck, ?_, advance_round_valid hRound hx⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have hTag := hDiv c (List.mem_toFinset.mpr hc)
    exact ⟨x, List.mem_cons_self, hTag.1, hValue ▸ hTag.2⟩
  · obtain ⟨y, hy, hFree, hyDiv⟩ := hUsed c hc
    exact ⟨y, List.mem_cons_of_mem _ hy, hFree, hyDiv⟩

end OMA.Erdos1052Z11TwelvePrefixTraversal
