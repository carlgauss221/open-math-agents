import Erdos1052Z11ShortFourthFloorData
import Erdos1052Z11WeightedSecondExteriorAfterCore45
import Erdos1052Z11PrimePureTail
import Erdos1052Z11ExtendedPrimePureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortFourthCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11PrimePureTail (primePureTailBound)
open OMA.Erdos1052Z11ExtendedPrimePureTail (extendedPureTailBound)
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 512

theorem coarse_cap_high_second {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W 58922351164924629223 * W 100000000000000000000 * W 100000000000000000000 *
      (B 4700000000000000000000 ^ 20 * primePureTailBound 4700000000000000000000) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem coarse_cap_high_third {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W 58922351164924629223 * W 62331255119565671263 * W 200000000000000000000 *
      (B 4700000000000000000000 ^ 20 * primePureTailBound 4700000000000000000000) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private def eligible (b p q r : ℕ) : Prop :=
  p < q ∧ q < r ∧ q < 100000000000000000000 ∧ r < 200000000000000000000 ∧ (¬ p ∣ q + 1) ∧
    (∀ c ∈ free b, ¬ (c ∣ p + 1 ∧ c ∣ q + 1) ∧ ¬ (c ∣ p + 1 ∧ c ∣ r + 1) ∧
      ¬ (c ∣ q + 1 ∧ c ∣ r + 1))

private instance (b p q r : ℕ) : Decidable (eligible b p q r) := by
  unfold eligible
  infer_instance

/-- The weighted bound is strict when both of the first two lower bounds for the
coarse comparisons are unavailable. -/
theorem weighted_short_fourth_cap {b p q r : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hqr : q < r) (hqHi : q < 100000000000000000000) (hrHi : r < 200000000000000000000)
    (hFree : ∀ c ∈ free b, ¬ (c ∣ p + 1 ∧ c ∣ q + 1) ∧ ¬ (c ∣ p + 1 ∧ c ∣ r + 1) ∧
      ¬ (c ∣ q + 1 ∧ c ∣ r + 1)) :
    seedRatio 382 78 * (∏ x ∈ insert r (insert q (insert p (coreWith2179742219647188991 b))), W x) *
      ((∏ v ∈ availableAfterShortFourth b p q r, B (rootFloorAfterShortFourth b p q r v)) *
        extendedPureTailBound 4700000000000000000000) < 2 := by
  obtain ⟨hIndependent, hpBound, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProd, hCompatible⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hProd
  change compatible b p q at hCompatible
  obtain ⟨hpq, hNoSupply, _⟩ := hCompatible
  have hpFirst : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hp, hpBound⟩
  have hpShort : p ∈ (farFirsts b).filter (fun p => p < 100000000000000000000) :=
    Finset.mem_filter.mpr ⟨hpFirst, hpq.trans hqHi⟩
  have checked : ∀ b ∈ partners,
      ∀ p ∈ (farFirsts b).filter (fun p => p < 100000000000000000000),
      ∀ q ∈ secondCandidates b, ∀ r ∈ secondCandidates b, eligible b p q r →
        seedRatio 382 78 * (∏ x ∈ insert r (insert q (insert p (coreWith2179742219647188991 b))), W x) *
          ((∏ v ∈ availableAfterShortFourth b p q r, B (rootFloorAfterShortFourth b p q r v)) *
            extendedPureTailBound 4700000000000000000000) < 2 := by
    decide +kernel
  exact checked b hb p hpShort q hq r hrList ⟨hpq, hqr, hqHi, hrHi, hNoSupply, hFree⟩

end OMA.Erdos1052Z11ShortFourthCaps
