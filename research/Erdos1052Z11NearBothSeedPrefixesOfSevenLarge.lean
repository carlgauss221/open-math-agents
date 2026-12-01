import Erdos1052Z11NearEightLargeActualNinth
import Erdos1052Z11NearEighteenBinaryPrefixExclusion
import Erdos1052Z11NearSevenLargeElevenPrefixExclusion
import Erdos1052Z11NearExponentCatalogOfSevenLarge

namespace OMA.Erdos1052Z11NearBothSeedPrefixesOfSevenLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEightLargeActualNinth
  (core45_near_eighteen_ten_small_catalog core45_near_seven_large_least_remaining_small)
open OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion (near_eighteen_prefix_prime_not_dvd_binary)
open OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion
  (core45_near_prefix_prime_not_dvd_eleven_at_seven_large)
open OMA.Erdos1052Z11NearExponentCatalogOfSevenLarge (core45_near_exponent_catalog_of_seven_large)

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

/-- Among the eleven small exteriors, only the last can divide either seed. -/
theorem core45_near_both_seed_factors_outside_ten_of_seven_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → G.card = 7 →
      ∃ U ⊆ S, U.card = 10 ∧ c ∈ U ∧
        (∀ p ∈ U, (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e)) ∧
        ∃ q ∈ T \ U, q ≤ 10 ^ 45 ∧ (∀ a ∈ T \ U, q ≤ a) ∧ S \ U = {q} ∧
          (∀ p ∈ S, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e → p = q) := by
  intro P T S G m e hCount hG
  obtain ⟨U, hUT, hUCard, hcU, hSmall, hCatalog⟩ :=
    core45_near_eighteen_ten_small_catalog h hS hm4 he4 hb hCore hc hcD hCount
  have hUS : U ⊆ S := fun p hp =>
    Finset.mem_filter.mpr ⟨hUT hp, (hSmall p hp).le.trans (by decide)⟩
  obtain ⟨q, hq, hqHi, hqMin, hqS⟩ :=
    core45_near_seven_large_least_remaining_small h hS hm4 he4 hb hCore hc hcD
      hCount hG hUS hUCard
  obtain ⟨_, _, hsPrime, hsMem, _⟩ :=
    core45_near_exponent_catalog_of_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  change m % 4 = 2 at hm4
  have hm : 2 * (m / 2) = m := by omega
  have hsOdd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have hNo (p : ℕ) (hp : p ∈ U) :
      (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e) := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (hUT hp)).1
    have hpPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
    constructor
    · rw [← hm]
      exact near_eighteen_prefix_prime_not_dvd_binary (hCatalog p hp) hsMem hpPrime hsPrime hsOdd
    · exact core45_near_prefix_prime_not_dvd_eleven_at_seven_large
        h hS hm4 he4 hb hCore hc hcD hCount hG hpPrime (hCatalog p hp)
  refine ⟨U, hUS, hUCard, hcU, hNo, q, hq, hqHi, hqMin, hqS, ?_⟩
  intro p hp hd
  have hpNot : p ∉ U := fun hIn => hd.elim (hNo p hIn).1 (hNo p hIn).2
  exact Finset.mem_singleton.mp (hqS ▸ Finset.mem_sdiff.mpr ⟨hp, hpNot⟩)

#print axioms core45_near_both_seed_factors_outside_ten_of_seven_large

end OMA.Erdos1052Z11NearBothSeedPrefixesOfSevenLarge
