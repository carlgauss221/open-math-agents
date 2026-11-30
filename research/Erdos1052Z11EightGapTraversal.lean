import Erdos1052Z11EightGapArithmetic
import Erdos1052Z11EightGapUVTables
import Erdos1052Z11TenPrefixTraversal
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightGapTraversal

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold lower_threshold_lt)
open OMA.Erdos1052Z11TenPrefixTables
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed recorded)
open OMA.Erdos1052Z11EightGapArithmetic
open OMA.Erdos1052Z11EightGapUVTables (sixthGapBlocks seventhGapBlocks)
open private free from Erdos1052Z11Core45FarSieveData
open private allowedEntry from Erdos1052Z11TenPrefixTraversal

def stageGapFour (b : ℕ) : Stage := ⟨4, 4700000000000000000000, fourthBlocks b⟩
def stageGapFive (b : ℕ) : Stage := ⟨3, 67000000000000000000000, fifthBlocks b⟩
def stageGapSix (b : ℕ) : Stage := ⟨2, 1100000000000000000000000, sixthGapBlocks b⟩
def stageGapSeven (b : ℕ) : Stage := ⟨1, 45000000000000000000000000, seventhGapBlocks b⟩
def stageGapEight (b : ℕ) : Stage := ⟨0, 220000000000000000000000000, eighthBlocks b⟩

/-- Skip a block when its interval cannot contain the next prime of a feasible prior. -/
def checkGapTail : List Stage → (ℕ × ℕ) → ℕ → List ℕ → List ℕ → Bool
  | [], R, _, _, _ => decide (gapNumerator R ≤ gapDenominator R)
  | stage :: later, R, last, prior, used =>
    let lo := max last (lowerThreshold R)
    let hi := nearUpper R (stage.remaining + 1) stage.cap
    stage.blocks.all fun block =>
      if block.upper ≤ lo ∨ hi < block.lower then true else
        block.entries.all fun e =>
          if lo < e.value ∧ e.value ≤ hi ∧ allowedEntry prior used e then
            checkGapTail later (extendProducts R e.value) e.value (e.value :: prior) (e.factors ++ used)
          else true

/-- Extract the branch for a feasible candidate, preserving the record of earlier free factors. -/
theorem take_gap_entry {b : ℕ} {S : Finset ℕ} {R : ℕ × ℕ} {last x d : ℕ}
    {prior used : List ℕ} {stage : Stage} {later : List Stage}
    (hCheck : checkGapTail (stage :: later) R last prior used = true)
    (hGood : soundBlocks b stage.blocks) (hKey : (x, d) ∈ keys stage.blocks)
    (hR : R.1 < 2 * R.2) (hOrder : last < x) (hCap : x ≤ stage.cap)
    (hFeasible : tenPrefixFeasible (extendProducts R x) x (stage.remaining + 2))
    (hNear : gapDenominator (extendProducts R x) * x ^ stage.remaining ≤
      gapNumerator (extendProducts R x) * (x + 1) ^ stage.remaining)
    (hPrior : ∀ y ∈ prior, y ∈ S ∧ y ≤ last) (hUsed : recorded b prior used)
    (hX : x ∈ S) (hSource : d = 0 ∨ d ∈ prior)
    (hDisjoint : ∀ c ∈ free b, ∀ y ∈ S, ∀ z ∈ S, c ∣ y + 1 → c ∣ z + 1 → y = z) :
    ∃ used', checkGapTail later (extendProducts R x) x (x :: prior) used' = true ∧
      recorded b (x :: prior) used' := by
  obtain ⟨block, hBlock, e, hEntry, hValue, hSourceEq⟩ := entry_exists hKey
  obtain ⟨hLower, hUpper, hDiv⟩ := hGood block (List.mem_toFinset.mpr hBlock) e (List.mem_toFinset.mpr hEntry)
  have hLo : max last (lowerThreshold R) < x := max_lt_iff.mpr ⟨hOrder, lower_threshold_lt hR hFeasible⟩
  have hHi : x ≤ nearUpper R (stage.remaining + 1) stage.cap :=
    le_near_upper ((Nat.zero_le last).trans_lt hOrder) hCap hNear
  have hSkip : ¬ (block.upper ≤ max last (lowerThreshold R) ∨
      nearUpper R (stage.remaining + 1) stage.cap < block.lower) := by
    rintro (h | h)
    · exact (not_le_of_gt hLo) ((hValue ▸ hUpper).trans h)
    · exact (not_lt_of_ge hHi) (h.trans_le (hValue ▸ hLower))
  have hAllowed : allowedEntry prior used e := by
    refine ⟨hSourceEq.symm ▸ hSource, ?_⟩
    intro c hc hcUsed
    obtain ⟨y, hy, hFree, hyDiv⟩ := hUsed c hcUsed
    have hxDiv := hValue ▸ (hDiv c hc).2
    have heq := hDisjoint c hFree y (hPrior y hy).1 x hX hyDiv hxDiv
    exact (not_le_of_gt hOrder) (heq ▸ (hPrior y hy).2)
  rw [checkGapTail] at hCheck
  have hBlockCheck := List.all_eq_true.mp hCheck block hBlock
  rw [if_neg hSkip] at hBlockCheck
  have hEntryCheck := List.all_eq_true.mp hBlockCheck e hEntry
  have hBranch : max last (lowerThreshold R) < e.value ∧
      e.value ≤ nearUpper R (stage.remaining + 1) stage.cap ∧ allowedEntry prior used e :=
    ⟨hValue.symm ▸ hLo, hValue.symm ▸ hHi, hAllowed⟩
  rw [if_pos hBranch, hValue] at hEntryCheck
  refine ⟨e.factors ++ used, hEntryCheck, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have hTag := hDiv c (List.mem_toFinset.mpr hc)
    exact ⟨x, List.mem_cons_self, hTag.1, hValue ▸ hTag.2⟩
  · obtain ⟨y, hy, hFree, hyDiv⟩ := hUsed c hc
    exact ⟨y, List.mem_cons_of_mem _ hy, hFree, hyDiv⟩

def gapStages (b : ℕ) : List Stage :=
  [stageGapFour b, stageGapFive b, stageGapSix b, stageGapSeven b, stageGapEight b]

def headGapCheck (b : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  checkGapTail (gapStages b) (prefixProducts b [p, q, r]) r [r, q, p] (initialUsed b [r, q, p])

end OMA.Erdos1052Z11EightGapTraversal
