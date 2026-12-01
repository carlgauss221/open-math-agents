import Erdos1052Z11FarExcludeSingleLargeNonseed2362
import Erdos1052Z11NearTenSeedExclusionAt2362
import Erdos1052Z11SeedFreeTenWeightAt2362
import Erdos1052Z11NearTenPrefixWeight488

namespace OMA.Erdos1052Z11ExcludeSingleLargeNonseedAtTwenty2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearTenPrefixWeight488 (core45_near_ten_small_prefix_weight_le_488)
open OMA.Erdos1052Z11NearTenSeedExclusionAt2362 (core45_near_prefix_insert_seed_free_at_2362)
open OMA.Erdos1052Z11SeedFreeTenWeightAt2362 (core45_seed_free_ten_weight_ge_489_at_2362)
open OMA.Erdos1052Z11FarExcludeSingleLargeNonseed2362 (core45_far_single_large_nonseed_eleven_ge_2366)
open OMA.Erdos1052Z11SingleLargeNonseedElevenLowerBound2362 (core45_single_large_nonseed_eleven_ge_2362)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- A close profile with one large prime outside both seeds cannot occur at exponent 2362. -/
theorem core45_near_single_large_nonseed_eleven_ne_2362 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2362 := by
  intro P T G m e N hCount hG hOne he
  obtain ⟨A, hAS, hACard, hcA, hCatalog, z, hz, hMin, hWeight⟩ :=
    core45_near_ten_small_prefix_weight_le_488 h hS hm4 he4 hb hCore hc hcD hCount hG
  have hDisjoint := core45_near_prefix_insert_seed_free_at_2362 h hS hm4 he4 hb hCore hc
    he hCount hG hOne hAS hcA hCatalog hz hMin
  obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
  have hTen : (insert z A).card = 10 := by rw [Finset.card_insert_of_notMem hzA, hACard]
  have hLower := core45_seed_free_ten_weight_ge_489_at_2362 h hS hm4 he4 hb hCore he
    hCount hG hOne (Finset.insert_subset hzS hAS) hTen hDisjoint
  omega

/-- In either profile the first remaining exponent with six large exteriors and one large nonseed is 2446. -/
theorem core45_single_large_nonseed_eleven_ge_2446_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2446 ≤ e := by
  intro P T G m e N hCount hG hOne
  have hOld : 2362 ≤ e := core45_single_large_nonseed_eleven_ge_2362 h hS hm4 he4 hb hCore
    hCount hG hOne
  have hNext : 2366 ≤ e := by
    by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hNear
      have hNe := core45_near_single_large_nonseed_eleven_ne_2362 h hS hm4 he4 hb hCore hc hcD
        hCount hG hOne
      change e % 4 = 2 at he4
      omega
    · exact core45_far_single_large_nonseed_eleven_ge_2366 h hS hm4 he4 hb hCore
        (fun c hc hcD => hNear ⟨c, hc, hcD⟩) hCount hG hOne
  by_contra! hHi
  have hSieve := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore hCount hG
    (by omega : 838 ≤ e) (by omega : e < 2764)
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1181 < t ∧ t < 1223) :=
    Finset.mem_filter.mpr ⟨hSieve, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 1181 < t ∧ t < 1223) = ∅ by decide +kernel] at hWindow
  exact Finset.notMem_empty _ hWindow

#print axioms core45_near_single_large_nonseed_eleven_ne_2362
#print axioms core45_single_large_nonseed_eleven_ge_2446_at_twenty

end OMA.Erdos1052Z11ExcludeSingleLargeNonseedAtTwenty2362
