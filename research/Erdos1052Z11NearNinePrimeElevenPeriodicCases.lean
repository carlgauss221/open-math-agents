import Erdos1052Z11NearNineLargePrimeElevenCap
import Erdos1052Z11NearPrimeElevenPeriodicRows
import Erdos1052Z11NearEighteenSophieSupport

namespace OMA.Erdos1052Z11NearNinePrimeElevenPeriodicCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNineLargePrimeElevenCap
  (core45_near_nine_large_prime_eleven_seed_half_le_124933)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicRows
  (nearPrimeElevenPeriodicRows prime_eleven_successor_of_periodic_row)
open OMA.Erdos1052Z11NearEighteenSophieSupport (core45_near_large_eleven_successor_no_small_prime)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- A prime normalized eleven seed excludes the listed periodic classes
of the eleven half-index by its successor. -/
theorem core45_near_nine_large_prime_eleven_seed_periodic_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 9 → Y.Prime →
      (Y ∈ G ∧ t.Prime ∧ 191 ≤ t ∧ t ≤ 124933) ∧
      (∀ q d a : ℕ, (q,d,a) ∈ nearPrimeElevenPeriodicRows → t % d ≠ a) := by
  intro P T G e t Y hCount hNine hY
  have hFields := core45_near_nine_large_prime_eleven_seed_half_le_124933
    h hS hm4 he4 hb hCore hc hcD hCount hNine hY
  have hYG := hFields.1
  have htPrime : t.Prime := hFields.2.1
  have htLo : 191 ≤ t := hFields.2.2.1
  refine ⟨hFields, ?_⟩
  intro q d a hRow hResidue
  have htOdd := htPrime.odd_of_ne_two (by omega)
  obtain ⟨p,hp,hpTwo,hpEleven,hpHi,hpDvd⟩ :=
    prime_eleven_successor_of_periodic_row hRow htOdd hResidue
  have heEq : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  rw [heEq] at hpDvd
  exact (core45_near_large_eleven_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
    hY (Finset.mem_filter.mp hYG).2 (dvd_refl Y) hp hpTwo hpEleven hpHi) hpDvd

#print axioms core45_near_nine_large_prime_eleven_seed_periodic_cases

end OMA.Erdos1052Z11NearNinePrimeElevenPeriodicCases
