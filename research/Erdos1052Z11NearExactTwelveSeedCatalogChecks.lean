import Erdos1052Z11NearExactTwelveSeedWindowProducts
import Erdos1052Z11NearExactTwelveBeforeEighthData
import Erdos1052Z11NearExactTwelveEighthSeedSupportData

namespace OMA.Erdos1052Z11NearExactTwelveSeedCatalogChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthList beforeEighthTable mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
  (eighthSeedCoreList eighthSeedSourceList eighthSeedCandidateList)
open OMA.Erdos1052Z11NearExactTwelveSeedWindowProducts (windowProductsAvoid)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem before_eighth_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (beforeEighthList b c).all windowProductsAvoid = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- Each of the first seven exterior primes is excluded from both finite seed windows. -/
theorem before_eighth_avoids_seed_windows {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ beforeEighthTable b c) : windowProductsAvoid p = true :=
  List.all_eq_true.mp (before_eighth_checked hb hc) p (mem_before_eighth_table.mp hp)

private theorem eighth_core_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (eighthSeedCoreList b c).all windowProductsAvoid = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem eighth_sources_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (beforeEighthList b c).all (fun d => (eighthSeedSourceList b c d).all windowProductsAvoid) = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- Every possible eighth prime congruent to one modulo four avoids both seed windows. -/
theorem eighth_avoids_seed_windows {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ eighthSeedCandidateList b c (beforeEighthList b c)) : windowProductsAvoid p = true := by
  simp only [eighthSeedCandidateList, List.mem_append, List.mem_flatMap] at hp
  rcases hp with hpCore | ⟨d, hd, hpSource⟩
  · exact List.all_eq_true.mp (eighth_core_checked hb hc) p hpCore
  · exact List.all_eq_true.mp (List.all_eq_true.mp (eighth_sources_checked hb hc) d hd) p hpSource

end OMA.Erdos1052Z11NearExactTwelveSeedCatalogChecks
