import Erdos1052Z11NearEightPrefixData
import Erdos1052Z11NearEightPrefixArithmetic
import Erdos1052Z11NearSixPrefixChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightPrefixChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (belowSeededCut)
open OMA.Erdos1052Z11NearSixPrefixArithmetic (nearFeasible)
open OMA.Erdos1052Z11NearEightPrefixArithmetic
  (thirdLimit fourthLimit fifthLimit sixthLimit belowSeededTwoCuts)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightCoreCandidates nearEightSourcePairs)
open OMA.Erdos1052Z11NearEightPrefixData (Block blocks keys sound_blocks core_covered source_covered)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private lower_lt_of_feasible linearUpper underUpper upper_ok_of_feasible
  from Erdos1052Z11NearSixPrefixChecks

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 512

/-- A candidate is supported by the enlarged core or by a source in the prefix. -/
def nearEightEligible (b c : ℕ) (rank : Fin 5) (earlier : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ nearEightCoreCandidates b c rank ∨
    ∃ d ∈ earlier, (d, x) ∈ nearEightSourcePairs b c rank

private def allowed (earlier : Finset ℕ) (d : ℕ) : Prop := d = 0 ∨ d ∈ earlier

private instance (earlier : Finset ℕ) (d : ℕ) : Decidable (allowed earlier d) := by
  unfold allowed
  infer_instance

private def scan (b c : ℕ) (rank : Fin 5) (earlier : Finset ℕ)
    (R : ℕ × ℕ) (k last : ℕ) (test : ℕ → Bool) : Bool :=
  let lo := max last (lowerThreshold R)
  let hi := linearUpper R k
  (blocks b c rank).all fun row =>
    if row.upper ≤ lo ∨ underUpper row.lower hi = false then true
    else row.entries.all fun (x, d) =>
      if lo < x ∧ underUpper x hi = true ∧ allowed earlier d then test x else true

private theorem under_upper_of_le {x y : ℕ} (h : x ≤ y) (hi : Option ℕ)
    (hy : underUpper y hi = true) : underUpper x hi = true := by
  cases hi with
  | none => rfl
  | some z =>
    exact decide_eq_true (h.trans (of_decide_eq_true hy : y ≤ z))

theorem scan_hit {b c k last x : ℕ} {rank : Fin 5} {earlier : Finset ℕ} {R : ℕ × ℕ}
    {test : ℕ → Bool} (hb : b ∈ partners) (hc : c ∈ closePrimes) (hrank : rank ≠ 0)
    (hScan : scan b c rank earlier R k last test = true)
    (hRaw : R.1 < 2 * R.2) (hOrder : last < x)
    (hEligible : nearEightEligible b c rank earlier x) (hFeasible : nearFeasible R k x) :
    test x = true := by
  obtain ⟨d, hdAllowed, hdKey⟩ : ∃ d, allowed earlier d ∧ (x, d) ∈ keys (blocks b c rank) := by
    rcases hEligible with hCore | ⟨d, hd, hPair⟩
    · exact ⟨0, Or.inl rfl, core_covered b hb c hc rank hrank x hCore⟩
    · exact ⟨d, Or.inr hd, source_covered b hb c hc rank hrank (d, x) hPair⟩
  obtain ⟨row, hRow, hEntry⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hdKey)
  obtain ⟨hRowLo, hRowHi⟩ := sound_blocks b hb c hc rank row hRow (x, d) hEntry
  have hLo := max_lt_iff.mpr ⟨hOrder, lower_lt_of_feasible hRaw hFeasible⟩
  have hHi := upper_ok_of_feasible ((Nat.zero_le last).trans_lt hOrder) hFeasible
  have hRowHi' := under_upper_of_le hRowLo _ hHi
  have hVisit : ¬ (row.upper ≤ max last (lowerThreshold R) ∨
      underUpper row.lower (linearUpper R k) = false) := by
    rintro (h | h)
    · exact (not_le_of_gt hLo) (hRowHi.trans h)
    · simp only [hRowHi', Bool.true_eq_false] at h
  rw [scan] at hScan
  have hRowCheck := List.all_eq_true.mp hScan row hRow
  rw [if_neg hVisit] at hRowCheck
  have hEntryCheck := List.all_eq_true.mp hRowCheck (x, d) hEntry
  have hBranch : max last (lowerThreshold R) < x ∧
      underUpper x (linearUpper R k) = true ∧ allowed earlier d := ⟨hLo, hHi, hdAllowed⟩
  simpa only [if_pos hBranch] using hEntryCheck

/-- Check both restrictions on the two primes left after the five-element prefix. -/
def checkAfterU (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 2 sixthLimit ∧ belowSeededTwoCuts R (lowerThreshold R + 1) (10 ^ 90))

def checkAfterS (b c p q r s : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 3 fifthLimit) &&
    scan b c 4 {p, q, r, s} R 3 s (fun u => checkAfterU (extendProducts R u))

def checkAfterR (b c p q r : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 4 fourthLimit) &&
    scan b c 3 {p, q, r} R 4 r (fun s => checkAfterS b c p q r s (extendProducts R s))

def checkAfterQ (b c p q : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 5 thirdLimit) &&
    scan b c 2 {p, q} R 5 q (fun r => checkAfterR b c p q r (extendProducts R r))

end OMA.Erdos1052Z11NearEightPrefixChecks
