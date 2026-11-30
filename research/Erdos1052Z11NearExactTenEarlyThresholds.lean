import Erdos1052Z11NearSecondChecks
import Erdos1052Z11NearThirdChecks

namespace OMA.Erdos1052Z11NearExactTenEarlyThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

private theorem base_checks : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    lowerThreshold (nearProducts b c) ≤ 106055467963126275281 := by
  decide +kernel

/-- The first three thresholds satisfy the numerical bounds inherited from the close-prime cutoffs. -/
theorem near_exact_ten_early_thresholds_sharp {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p) :
    lowerThreshold (nearProducts b c) ≤ 106055467963126275281 ∧
    lowerThreshold (extendProducts (nearProducts b c) p) ≤ 222 * 10 ^ 19 ∧
    lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) ≤ 118 * 10 ^ 20 := by
  have hFirst := (near_second_checks hb hc hp).2.1
  have hSecond := (near_third_checks hb hc hp hq).2.1
  change 240 * lowerThreshold (extendProducts (nearProducts b c) p) + 1 ≤ 531 * 10 ^ 21 at hFirst
  change 256 * lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) + 1 ≤
    302 * 10 ^ 22 at hSecond
  exact ⟨base_checks b hb c hc, by omega, by omega⟩

/-- A uniform bound for the thresholds before selecting the first three exterior primes. -/
theorem near_exact_ten_early_thresholds {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p) :
    lowerThreshold (nearProducts b c) ≤ 10 ^ 30 ∧
    lowerThreshold (extendProducts (nearProducts b c) p) ≤ 10 ^ 30 ∧
    lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) ≤ 10 ^ 30 := by
  obtain ⟨hBase,hFirst,hSecond⟩ := near_exact_ten_early_thresholds_sharp hb hc hp hq
  exact ⟨hBase.trans (by decide +kernel), hFirst.trans (by decide +kernel),
    hSecond.trans (by decide +kernel)⟩

end OMA.Erdos1052Z11NearExactTenEarlyThresholds
