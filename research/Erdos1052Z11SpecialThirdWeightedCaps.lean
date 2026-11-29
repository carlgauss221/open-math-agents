import Erdos1052Z11SpecialThirdCompanions
import Erdos1052Z11SupplyingPairCaps
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialThirdWeightedCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11SpecialThirdCompanions (specialCompanions)
open OMA.Erdos1052Z11SupplyingPairCaps (extendedCore)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound)
open private free from Erdos1052Z11Core45FarSieveData
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- The unused factors after inserting the supplying pair and its companion. -/
def availableWithSpecial (b t : ℕ) : Finset ℕ :=
  insert 1149339649797187947661 (insert t ((free b).filter (fun c =>
    ¬ c ∣ t + 1 ∧ ¬ c ∣ 574669824898593973831 + 1)))

/-- A further candidate cannot reuse factors of the first two successors. -/
def rootCandidatesWithSpecial (b t : ℕ) : Finset ℕ :=
  (secondCandidates b).filter (fun x => ∀ c ∈ free b,
    ¬ ((c ∣ t + 1 ∨ c ∣ 574669824898593973831 + 1) ∧ c ∣ x + 1))

/-- The smallest surviving candidate assigned to the largest available factor `r`,
with the upper limit as the default. -/
def rootFloorWithSpecial (b t r : ℕ) : ℕ :=
  (insert 6700000000000000000000 ((rootCandidatesWithSpecial b t).filter (fun x =>
    1149339649797187947662 ≤ x ∧ r ∣ x + 1 ∧
      ∀ s ∈ availableWithSpecial b t, s ∣ x + 1 → s ≤ r))).min' (by simp)

theorem floor_bounds_with_special {b t : ℕ} (_hb : b ∈ partners) (_ht : t ∈ specialCompanions b)
    (r : ℕ) (_hr : r ∈ availableWithSpecial b t) :
    2 ≤ rootFloorWithSpecial b t r ∧ rootFloorWithSpecial b t r ≤ 6700000000000000000000 := by
  unfold rootFloorWithSpecial
  refine ⟨Finset.le_min' _ _ _ ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · decide
  · exact (by decide : 2 ≤ 1149339649797187947662).trans (Finset.mem_filter.mp hx).2.1

theorem root_floor_cover_with_special {b t x : ℕ}
    (_hb : b ∈ partners) (_ht : t ∈ specialCompanions b)
    (hx : x ∈ rootCandidatesWithSpecial b t) (hxLo : 1149339649797187947662 ≤ x)
    (hHasFactor : ∃ r ∈ availableWithSpecial b t, r ∣ x + 1) :
    ∃ r ∈ availableWithSpecial b t, r ∣ x + 1 ∧ rootFloorWithSpecial b t r ≤ x := by
  let factors := (availableWithSpecial b t).filter (fun r => r ∣ x + 1)
  have hFactors : factors.Nonempty := by
    obtain ⟨r, hr, hd⟩ := hHasFactor
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hd⟩⟩
  let r := factors.max' hFactors
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp (Finset.max'_mem factors hFactors)
  refine ⟨r, hr, hd, ?_⟩
  unfold rootFloorWithSpecial
  apply Finset.min'_le
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, hxLo, hd, ?_⟩))
  intro s hs hsDvd
  exact Finset.le_max' factors s (Finset.mem_filter.mpr ⟨hs, hsDvd⟩)

theorem weighted_cap_with_special {b t : ℕ} (hb : b ∈ partners) (ht : t ∈ specialCompanions b) :
    seedRatio 382 78 * (∏ r ∈ insert t (extendedCore b), W r) *
      ((∏ r ∈ availableWithSpecial b t, B (rootFloorWithSpecial b t r)) *
        pureTailBound 1149339649797187947662) < 2 := by
  have checked : ∀ b ∈ partners, ∀ t ∈ specialCompanions b,
      seedRatio 382 78 * (∏ r ∈ insert t (extendedCore b), W r) *
        ((∏ r ∈ availableWithSpecial b t, B (rootFloorWithSpecial b t r)) *
          pureTailBound 1149339649797187947662) < 2 := by
    decide +kernel
  exact checked b hb t ht

end OMA.Erdos1052Z11SpecialThirdWeightedCaps
