import Erdos1052Z11TwelvePrefixStages
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightPrefixTraversal

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixTables
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed recorded)
open OMA.Erdos1052Z11TwelveRoundedBounds
open OMA.Erdos1052Z11TwelvePrefixStages (stages)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11OrderedPrefixBlocks (checkOrderedBlocks checked_intersecting_block)
open private allowedEntry from Erdos1052Z11TenPrefixTraversal
open private free from Erdos1052Z11Core45FarSieveData

/-- Traverse the certified exterior tables and test the condition on the ninth exterior.
A terminal block test may certify every ninth exterior in a closed interval at once. -/
def checkFarTwelveTail (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool) :
    List Stage → (ℕ × ℕ) → ℕ → List ℕ → List ℕ → Bool
  | [], I, last, _, _ => leaf I last
  | stage :: later, I, last, prior, used =>
    let lo := max last (roundLower I)
    let hi := roundUpper I (stage.remaining + 1) stage.cap
    if later.isEmpty = true ∧ skip I (lo + 1) hi = true then true else
      checkOrderedBlocks lo hi (fun block =>
        if later.isEmpty = true ∧ skip I (max (lo + 1) block.lower) (min hi block.upper) = true then
          true
        else
          block.entries.all fun e =>
            if lo < e.value ∧ e.value ≤ hi ∧ allowedEntry prior used e then
              checkFarTwelveTail leaf skip later (advanceRound I e.value)
                e.value (e.value :: prior) (e.factors ++ used)
            else true) stage.blocks

/-- Extract the branch for a feasible candidate, preserving the record of earlier free factors. -/
theorem take_far_twelve_entry
    (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (hSkip : ∀ {I : ℕ × ℕ} {lo hi x : ℕ}, 0 < x → lo ≤ x → x ≤ hi →
      skip I lo hi = true → leaf (advanceRound I x) x = true) {b : ℕ} {S : Finset ℕ} {R I : ℕ × ℕ} {last x d : ℕ}
    {prior used : List ℕ} {stage : Stage} {later : List Stage}
    (hCheck : checkFarTwelveTail leaf skip (stage :: later) I last prior used = true)
    (hRound : RoundValid R I) (hDen : 0 < R.2)
    (hSorted : stage.blocks.Pairwise (fun a b => a.lower ≤ b.lower))
    (hGood : soundBlocks b stage.blocks) (hKey : (x, d) ∈ keys stage.blocks)
    (hOrder : last < x) (hCap : x ≤ stage.cap)
    (hFeasible : tenPrefixFeasible (extendProducts R x) x stage.remaining)
    (hPrior : ∀ y ∈ prior, y ∈ S ∧ y ≤ last) (hUsed : recorded b prior used)
    (hX : x ∈ S) (hSource : d = 0 ∨ d ∈ prior)
    (hDisjoint : ∀ c ∈ free b, ∀ y ∈ S, ∀ z ∈ S, c ∣ y + 1 → c ∣ z + 1 → y = z) :
    ∃ used', checkFarTwelveTail leaf skip later (advanceRound I x) x (x :: prior) used' = true ∧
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
  have hEntryCheck : checkFarTwelveTail leaf skip later (advanceRound I x) x (x :: prior) (e.factors ++ used) = true := by
    by_cases hWhole : later.isEmpty = true ∧
        skip I (max last (roundLower I) + 1) (roundUpper I (stage.remaining + 1) stage.cap) = true
    · obtain ⟨hNil, hSafe⟩ := hWhole
      have hEq : later = [] := by simpa using hNil
      rw [hEq, checkFarTwelveTail]
      exact hSkip hx (Nat.succ_le_of_lt hLo) hHi hSafe
    · rw [checkFarTwelveTail, if_neg hWhole] at hCheck
      have hBlockLo : block.lower ≤ x := hValue ▸ hLower
      have hBlockHi : x ≤ block.upper := hValue ▸ hUpper
      have hBlockCheck := checked_intersecting_block hSorted hCheck hBlock
        (hBlockLo.trans hHi) (hLo.trans_le hBlockHi)
      by_cases hFast : later.isEmpty = true ∧
          skip I (max (max last (roundLower I) + 1) block.lower)
            (min (roundUpper I (stage.remaining + 1) stage.cap) block.upper) = true
      · obtain ⟨hNil, hSafe⟩ := hFast
        have hEq : later = [] := by simpa using hNil
        rw [hEq, checkFarTwelveTail]
        exact hSkip hx (max_le_iff.mpr ⟨Nat.succ_le_of_lt hLo, hBlockLo⟩)
          (le_min hHi hBlockHi) hSafe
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


/-- Begin with the three catalogued exterior primes and their recorded free factors. -/
def farHeadCheck (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (b : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  checkFarTwelveTail leaf skip (stages b) (initialRound (prefixProducts b [p,q,r]))
    r [r,q,p] (initialUsed b [r,q,p])

def farHeadAt (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (b i : ℕ) : Bool :=
  farHeadCheck leaf skip b ((twelvePrefixHeads b)[i]?.getD (0,0,0))

theorem far_head_at_index (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (b : ℕ) (i : Fin (twelvePrefixHeads b).length) :
    farHeadAt leaf skip b i.val = farHeadCheck leaf skip b ((twelvePrefixHeads b).get i) := by
  unfold farHeadAt
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

theorem far_head_check_in_slice {leaf : (ℕ × ℕ) → ℕ → Bool}
    {skip : (ℕ × ℕ) → ℕ → ℕ → Bool} {b start len : ℕ}
    (h : (List.range len).all (fun j => farHeadAt leaf skip b (start + j)) = true)
    (i : ℕ) (hi : start ≤ i) (hiHi : i < start + len) : farHeadAt leaf skip b i = true := by
  have hIndex : i - start < len := by omega
  have hCell := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hIndex)
  simpa only [Nat.add_sub_of_le hi] using hCell

#print axioms take_far_twelve_entry
#print axioms far_head_check_in_slice

end OMA.Erdos1052Z11FarEightPrefixTraversal
