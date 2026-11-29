import Erdos1052Z11SecondCoreSieve
import Erdos1052Z11FourthHighCoreSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortFourthCaps

open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FourthHighCoreSieve (highCoreCandidates)
open private free from Erdos1052Z11Core45FarSieveData

/-- The three outside primes and the unused factors of the original core. -/
def availableAfterShortFourth (b p q r : ℕ) : Finset ℕ :=
  ({p, q, r} : Finset ℕ) ∪
    (free b).filter (fun c => ¬ c ∣ p + 1 ∧ ¬ c ∣ q + 1 ∧ ¬ c ∣ r + 1)

/-- Candidate primes from the two supported windows and the exceptional successor. -/
def windowCandidates (b : ℕ) : Finset ℕ :=
  secondCandidates b ∪ highCoreCandidates b ∪ {57036999860165631842623}

/-- Retain candidates at the new lower cutoff whose successors use no already used core factor. -/
def rootCandidatesAfterShortFourth (b p q r : ℕ) : Finset ℕ :=
  (windowCandidates b).filter (fun x => 4700000000000000000000 ≤ x ∧
    ∀ c ∈ free b, ¬ ((c ∣ p + 1 ∨ c ∣ q + 1 ∨ c ∣ r + 1) ∧ c ∣ x + 1))

/-- Assign each candidate to its largest available successor factor and take the lowest
candidate for each factor, with the upper cutoff as the default. -/
def rootFloorAfterShortFourth (b p q r v : ℕ) : ℕ :=
  (insert 200000000000000000000000 ((rootCandidatesAfterShortFourth b p q r).filter (fun x =>
    v ∣ x + 1 ∧ ∀ c ∈ availableAfterShortFourth b p q r, c ∣ x + 1 → c ≤ v))).min'
    (by simp)

theorem floor_bounds_after_short_fourth (b p q r v : ℕ) :
    2 ≤ rootFloorAfterShortFourth b p q r v ∧
      rootFloorAfterShortFourth b p q r v ≤ 200000000000000000000000 := by
  unfold rootFloorAfterShortFourth
  refine ⟨Finset.le_min' _ _ _ ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · decide
  · have hLo := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    exact (by decide : 2 ≤ 4700000000000000000000).trans hLo

theorem root_floor_cover_after_short_fourth {b p q r x : ℕ}
    (hx : x ∈ rootCandidatesAfterShortFourth b p q r)
    (hHasFactor : ∃ v ∈ availableAfterShortFourth b p q r, v ∣ x + 1) :
    ∃ v ∈ availableAfterShortFourth b p q r, v ∣ x + 1 ∧
      rootFloorAfterShortFourth b p q r v ≤ x := by
  let factors := (availableAfterShortFourth b p q r).filter (fun v => v ∣ x + 1)
  have hFactors : factors.Nonempty := by
    obtain ⟨v, hv, hd⟩ := hHasFactor
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩⟩
  let v := factors.max' hFactors
  obtain ⟨hv, hd⟩ := Finset.mem_filter.mp (Finset.max'_mem factors hFactors)
  refine ⟨v, hv, hd, ?_⟩
  unfold rootFloorAfterShortFourth
  apply Finset.min'_le
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, hd, ?_⟩))
  intro c hc hcDvd
  exact Finset.le_max' factors c (Finset.mem_filter.mpr ⟨hc, hcDvd⟩)

end OMA.Erdos1052Z11ShortFourthCaps
