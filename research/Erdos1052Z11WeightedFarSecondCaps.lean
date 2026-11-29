import Erdos1052Z11FarRootsAfterFirst
import Erdos1052Z11PureTailAt900Quintillion
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedFarSecondCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts availableAfter rootCandidatesAfter)
open OMA.Erdos1052Z11PureTailAt900Quintillion (pureTailBound)
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- The smallest surviving candidate at the new floor assigned to `r`, using the
largest available factor of its successor. The upper limit is the default. -/
def rootFloorAfter (b p r : ℕ) : ℕ :=
  (insert 6700000000000000000000 ((rootCandidatesAfter b p).filter (fun q =>
    900000000000000000000 ≤ q ∧ r ∣ q + 1 ∧
      ∀ s ∈ availableAfter b p, s ∣ q + 1 → s ≤ r))).min' (by simp)

theorem floor_bounds_after {b p : ℕ} (_hb : b ∈ partners) (_hp : p ∈ farFirsts b)
    (r : ℕ) (_hr : r ∈ availableAfter b p) :
    2 ≤ rootFloorAfter b p r ∧ rootFloorAfter b p r ≤ 6700000000000000000000 := by
  unfold rootFloorAfter
  refine ⟨Finset.le_min' _ _ _ ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · decide
  · exact (by decide : 2 ≤ 900000000000000000000).trans (Finset.mem_filter.mp hq).2.1

theorem root_floor_cover_after {b p q : ℕ} (_hb : b ∈ partners) (_hp : p ∈ farFirsts b)
    (hq : q ∈ rootCandidatesAfter b p) (hqLo : 900000000000000000000 ≤ q)
    (hHasFactor : ∃ r ∈ availableAfter b p, r ∣ q + 1) :
    ∃ r ∈ availableAfter b p, r ∣ q + 1 ∧ rootFloorAfter b p r ≤ q := by
  let factors := (availableAfter b p).filter (fun r => r ∣ q + 1)
  have hFactors : factors.Nonempty := by
    obtain ⟨r, hr, hd⟩ := hHasFactor
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hd⟩⟩
  let r := factors.max' hFactors
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp (Finset.max'_mem factors hFactors)
  refine ⟨r, hr, hd, ?_⟩
  unfold rootFloorAfter
  apply Finset.min'_le
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, hqLo, hd, ?_⟩))
  intro s hs hsDvd
  exact Finset.le_max' factors s (Finset.mem_filter.mpr ⟨hs, hsDvd⟩)

theorem weighted_cap_after {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ farFirsts b) :
    seedRatio 382 78 * (∏ r ∈ insert p (coreWith2179742219647188991 b), W r) *
      ((∏ r ∈ availableAfter b p, B (rootFloorAfter b p r)) * pureTailBound) < 2 := by
  have checked : ∀ b ∈ partners, ∀ p ∈ farFirsts b,
      seedRatio 382 78 * (∏ r ∈ insert p (coreWith2179742219647188991 b), W r) *
        ((∏ r ∈ availableAfter b p, B (rootFloorAfter b p r)) * pureTailBound) < 2 := by
    decide +kernel
  exact checked b hb p hp

end OMA.Erdos1052Z11WeightedFarSecondCaps
