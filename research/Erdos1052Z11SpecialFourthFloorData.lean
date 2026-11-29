import Erdos1052Z11SecondCoreSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialFourthWeightedCaps

open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open private free from Erdos1052Z11Core45FarSieveData

/-- The factors still available after inserting the distinguished fourth prime. -/
def availableAfterSpecialFourth (b p q r : ℕ) : Finset ℕ :=
  insert 1149339649797187947661
    ((({p, q, r} : Finset ℕ).erase 574669824898593973831) ∪
      (free b).filter (fun c => ¬ c ∣ p + 1 ∧ ¬ c ∣ q + 1 ∧ ¬ c ∣ r + 1))

/-- List of possible successors above the distinguished fourth prime after reserving
the free factors already used by the first three primes. -/
def rootCandidatesAfterSpecialFourth (b p q r : ℕ) : Finset ℕ :=
  (secondCandidates b).filter (fun x => 1149339649797187947661 < x ∧
    ∀ c ∈ free b, ¬ ((c ∣ p + 1 ∨ c ∣ q + 1 ∨ c ∣ r + 1) ∧ c ∣ x + 1))

/-- A candidate is assigned to its largest available factor. Take the smallest
candidate assigned to `v`, with the upper limit as the default. -/
def rootFloorAfterSpecialFourth (b p q r v : ℕ) : ℕ :=
  (insert 6700000000000000000000 ((rootCandidatesAfterSpecialFourth b p q r).filter (fun x =>
    v ∣ x + 1 ∧ ∀ c ∈ availableAfterSpecialFourth b p q r, c ∣ x + 1 → c ≤ v))).min'
    (by simp)

theorem floor_bounds_after_special_fourth (b p q r v : ℕ) :
    2 ≤ rootFloorAfterSpecialFourth b p q r v ∧
      rootFloorAfterSpecialFourth b p q r v ≤ 6700000000000000000000 := by
  unfold rootFloorAfterSpecialFourth
  refine ⟨Finset.le_min' _ _ _ ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · decide
  · have hLo := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    exact (by decide : 2 ≤ 1149339649797187947661).trans (Nat.le_of_lt hLo)

theorem root_floor_cover_after_special_fourth {b p q r x : ℕ}
    (hx : x ∈ rootCandidatesAfterSpecialFourth b p q r)
    (_hxLo : 1149339649797187947661 < x)
    (hHasFactor : ∃ v ∈ availableAfterSpecialFourth b p q r, v ∣ x + 1) :
    ∃ v ∈ availableAfterSpecialFourth b p q r, v ∣ x + 1 ∧
      rootFloorAfterSpecialFourth b p q r v ≤ x := by
  let factors := (availableAfterSpecialFourth b p q r).filter (fun v => v ∣ x + 1)
  have hFactors : factors.Nonempty := by
    obtain ⟨v, hv, hd⟩ := hHasFactor
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩⟩
  let v := factors.max' hFactors
  obtain ⟨hv, hd⟩ := Finset.mem_filter.mp (Finset.max'_mem factors hFactors)
  refine ⟨v, hv, hd, ?_⟩
  unfold rootFloorAfterSpecialFourth
  apply Finset.min'_le
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, hd, ?_⟩))
  intro c hc hcDvd
  exact Finset.le_max' factors c (Finset.mem_filter.mpr ⟨hc, hcDvd⟩)

end OMA.Erdos1052Z11SpecialFourthWeightedCaps
