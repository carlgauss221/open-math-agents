import Erdos1052Z11NearSevenLargeAtEighteen
import Erdos1052Z11NearExponentCatalogOfSevenLarge

namespace OMA.Erdos1052Z11NearEighteenExponentWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.Erdos1052Z11NearExponentCatalogOfSevenLarge (core45_near_exponent_catalog_of_seven_large)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
  (nearSevenLargeElevenPrimeIndices)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices)

set_option maxRecDepth 11000
set_option maxHeartbeats 4200000

/-- Both seed exponents are confined to explicit ranges in the close
profiles with at most eighteen simple exteriors. -/
theorem core45_near_eighteen_exponent_window {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    let t := e / 2
    T.card ≤ 18 →
      5006 ≤ m ∧ m ≤ 109442 ∧ (m / 2).Prime ∧ m / 2 ∈ nearEighteenBinaryHalfIndices ∧
      382 ≤ e ∧ e ≤ 124634 ∧
      ((t.Prime ∧ t ∈ nearSevenLargeElevenPrimeIndices) ∨ t = 191 ^ 2 ∨
        t = 191 * 193 ∨ t = 193 ^ 2) := by
  intro P T m e t hCount
  have hG := core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  exact core45_near_exponent_catalog_of_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG

#print axioms core45_near_eighteen_exponent_window

end OMA.Erdos1052Z11NearEighteenExponentWindow
