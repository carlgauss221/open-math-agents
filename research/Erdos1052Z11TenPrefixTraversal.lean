import Erdos1052Z11TenPrefixRanges
import Erdos1052Z11TenPrefixTablesData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixTraversal

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts tenPrefixChecks tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold upperThreshold lower_threshold_lt le_upper_threshold)
open OMA.Erdos1052Z11TenPrefixTables
open private free freeList from Erdos1052Z11Core45FarSieveData

/-- A rank records the remaining number of weights, the cap and its candidates. -/
structure Stage where
  remaining : ℕ
  cap : ℕ
  blocks : List Block

def stageFour (b : ℕ) : Stage := ⟨6, 4700000000000000000000, fourthBlocks b⟩
def stageFive (b : ℕ) : Stage := ⟨5, 100000000000000000000000, fifthBlocks b⟩
def stageSix (b : ℕ) : Stage := ⟨4, 1700000000000000000000000, sixthBlocks b⟩
def stageSeven (b : ℕ) : Stage := ⟨3, 90000000000000000000000000, seventhBlocks b⟩
def stageEight (b : ℕ) : Stage := ⟨2, 600000000000000000000000000, eighthBlocks b⟩

private def allowedEntry (prior used : List ℕ) (e : Entry) : Prop :=
  (e.source = 0 ∨ e.source ∈ prior) ∧ ∀ c ∈ e.factors.toFinset, c ∉ used

private instance (prior used : List ℕ) (e : Entry) : Decidable (allowedEntry prior used e) := by
  unfold allowedEntry
  infer_instance

/-- Skip a block when its interval cannot contain the next prime of a feasible prior. -/
def checkTail : List Stage → (ℕ × ℕ) → ℕ → List ℕ → List ℕ → Bool
  | [], R, _, _, _ => decide (tenPrefixChecks R)
  | stage :: later, R, last, prior, used =>
    let lo := max last (lowerThreshold R)
    let hi := upperThreshold R (stage.remaining + 1) stage.cap
    stage.blocks.all fun block =>
      if block.upper ≤ lo ∨ hi < block.lower then true else
        block.entries.all fun e =>
          if lo < e.value ∧ e.value ≤ hi ∧ allowedEntry prior used e then
            checkTail later (extendProducts R e.value) e.value (e.value :: prior) (e.factors ++ used)
          else true

private def freeFactors (b x : ℕ) : List ℕ := (freeList b).filter (fun c => decide (c ∣ x + 1))

def initialUsed (b : ℕ) (prior : List ℕ) : List ℕ := prior.flatMap (freeFactors b)

def recorded (b : ℕ) (prior used : List ℕ) : Prop :=
  ∀ c ∈ used, ∃ y ∈ prior, c ∈ free b ∧ c ∣ y + 1

theorem initial_recorded (b : ℕ) (prior : List ℕ) : recorded b prior (initialUsed b prior) := by
  intro c hc
  obtain ⟨y, hy, hcy⟩ := List.mem_flatMap.mp hc
  obtain ⟨hFree, hDiv⟩ := List.mem_filter.mp hcy
  exact ⟨y, hy, List.mem_toFinset.mpr hFree, of_decide_eq_true hDiv⟩

/-- Extract the branch for a feasible candidate, preserving the record of earlier free factors. -/
theorem take_entry {b : ℕ} {S : Finset ℕ} {R : ℕ × ℕ} {last x d : ℕ}
    {prior used : List ℕ} {stage : Stage} {later : List Stage}
    (hCheck : checkTail (stage :: later) R last prior used = true)
    (hGood : soundBlocks b stage.blocks) (hKey : (x, d) ∈ keys stage.blocks)
    (hR : R.1 < 2 * R.2) (hOrder : last < x) (hCap : x ≤ stage.cap)
    (hFeasible : tenPrefixFeasible (extendProducts R x) x stage.remaining)
    (hPrior : ∀ y ∈ prior, y ∈ S ∧ y ≤ last) (hUsed : recorded b prior used)
    (hX : x ∈ S) (hSource : d = 0 ∨ d ∈ prior)
    (hDisjoint : ∀ c ∈ free b, ∀ y ∈ S, ∀ z ∈ S, c ∣ y + 1 → c ∣ z + 1 → y = z) :
    ∃ used', checkTail later (extendProducts R x) x (x :: prior) used' = true ∧
      recorded b (x :: prior) used' := by
  obtain ⟨block, hBlock, e, hEntry, hValue, hSourceEq⟩ := entry_exists hKey
  obtain ⟨hLower, hUpper, hDiv⟩ := hGood block (List.mem_toFinset.mpr hBlock) e (List.mem_toFinset.mpr hEntry)
  have hLo : max last (lowerThreshold R) < x := max_lt_iff.mpr ⟨hOrder, lower_threshold_lt hR hFeasible⟩
  have hHi : x ≤ upperThreshold R (stage.remaining + 1) stage.cap :=
    le_upper_threshold ((Nat.zero_le last).trans_lt hOrder) hCap hFeasible
  have hSkip : ¬ (block.upper ≤ max last (lowerThreshold R) ∨
      upperThreshold R (stage.remaining + 1) stage.cap < block.lower) := by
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
  rw [checkTail] at hCheck
  have hBlockCheck := List.all_eq_true.mp hCheck block hBlock
  rw [if_neg hSkip] at hBlockCheck
  have hEntryCheck := List.all_eq_true.mp hBlockCheck e hEntry
  have hBranch : max last (lowerThreshold R) < e.value ∧
      e.value ≤ upperThreshold R (stage.remaining + 1) stage.cap ∧ allowedEntry prior used e :=
    ⟨hValue.symm ▸ hLo, hValue.symm ▸ hHi, hAllowed⟩
  rw [if_pos hBranch, hValue] at hEntryCheck
  refine ⟨e.factors ++ used, hEntryCheck, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have hTag := hDiv c (List.mem_toFinset.mpr hc)
    exact ⟨x, List.mem_cons_self, hTag.1, hValue ▸ hTag.2⟩
  · obtain ⟨y, hy, hFree, hyDiv⟩ := hUsed c hc
    exact ⟨y, List.mem_cons_of_mem _ hy, hFree, hyDiv⟩

theorem prior_cons {S : Finset ℕ} {x last : ℕ} {prior : List ℕ}
    (hPrior : ∀ y ∈ prior, y ∈ S ∧ y ≤ last) (hx : x ∈ S) (hOrder : last < x) :
    ∀ y ∈ x :: prior, y ∈ S ∧ y ≤ x := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨hx, le_rfl⟩
  · exact ⟨(hPrior y hy).1, (hPrior y hy).2.trans hOrder.le⟩

def stages (b : ℕ) : List Stage :=
  [stageFour b, stageFive b, stageSix b, stageSeven b, stageEight b]

def headCheck (b : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  checkTail (stages b) (prefixProducts b [p, q, r]) r [r, q, p] (initialUsed b [r, q, p])

end OMA.Erdos1052Z11TenPrefixTraversal
