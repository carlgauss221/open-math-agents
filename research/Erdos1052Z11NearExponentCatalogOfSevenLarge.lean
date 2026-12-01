import Erdos1052Z11NearExponentBoundsOfSevenLarge
import Erdos1052Z11NearSevenLargeElevenIndexCatalog
import Erdos1052Z11NearEighteenBinaryHalfCatalog

namespace OMA.Erdos1052Z11NearExponentCatalogOfSevenLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExponentBoundsOfSevenLarge (core45_near_exponent_bounds_of_seven_large)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
  (nearSevenLargeElevenPrimeIndices core45_near_seven_large_eleven_index_cases)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)

set_option maxRecDepth 11000
set_option maxHeartbeats 4200000

/-- Both seed exponents are confined to explicit ranges in the close
profiles with at most eighteen simple exteriors. -/
theorem core45_near_exponent_catalog_of_seven_large {n b c : ℕ}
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
    let t := e / 2
    T.card ≤ 18 → G.card = 7 →
      5006 ≤ m ∧ m ≤ 109442 ∧ (m / 2).Prime ∧ m / 2 ∈ nearEighteenBinaryHalfIndices ∧
      382 ≤ e ∧ e ≤ 124634 ∧
      ((t.Prime ∧ t ∈ nearSevenLargeElevenPrimeIndices) ∨ t = 191 ^ 2 ∨
        t = 191 * 193 ∨ t = 193 ^ 2) := by
  intro P T G m e t hCount hG
  obtain ⟨hmHi, heHi⟩ := core45_near_exponent_bounds_of_seven_large
    h hS hm4 he4 hb hCore hc hcD hCount hG
  change m ≤ 109630 at hmHi
  obtain ⟨hmLo, hmCases⟩ :=
    core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  change (m / 2).Prime ∨ 12530018 ≤ m at hmCases
  obtain ⟨hmIn, hmTight⟩ :=
    core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hmHi
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have heLo : 382 ≤ e := by
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
    omega
  exact ⟨hmLo, hmTight, hmCases.resolve_right (by omega), hmIn, heLo, heHi,
    core45_near_seven_large_eleven_index_cases h hS hm4 he4 hb hCore hc hcD hCount hG⟩

#print axioms core45_near_exponent_catalog_of_seven_large

end OMA.Erdos1052Z11NearExponentCatalogOfSevenLarge
