import Erdos1052Z11NearThreeNonseedConsequences
import Erdos1052Z11NearEighteenSophieSupport
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
import Erdos1052Z11NearElevenWitnessTable

namespace OMA.Erdos1052Z11NearElevenHalfIndexOfThreeNonseeds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearThreeNonseedConsequences (core45_near_eleven_prime_of_three_nonseeds)
open OMA.Erdos1052Z11NearEighteenSophieSupport (core45_near_large_eleven_successor_no_small_prime)
open OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
  (survivorIndices near_eleven_mem_witness_or_survivor)
open OMA.Erdos1052Z11NearElevenWitnessTable (near_eleven_successor_witness)
open OMA.Erdos1052Z11NearElevenSuccessorRows (eleven_successor_row_sound)

/-- Refine the eleven half-index using forbidden prime divisors of the
successor of the sole large eleven factor. -/
theorem core45_near_eleven_half_index_of_three_nonseeds {n b c : ℕ}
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
    T.card ≤ 18 → N.card = 3 → e / 2 ∈ survivorIndices := by
  intro P T G m e N hCount hThree
  let Y := (1 + 11 ^ e) / 122
  obtain ⟨hYG,hYPrime,_,htCatalog⟩ :=
    core45_near_eleven_prime_of_three_nonseeds h hS hm4 he4 hb hCore hc hcD hCount hThree
  change Y ∈ G at hYG
  change Y.Prime at hYPrime
  rcases near_eleven_mem_witness_or_survivor htCatalog with htWitness | htSurvivor
  · obtain ⟨r,hRow,hrPrime⟩ := near_eleven_successor_witness htWitness
    obtain ⟨hrOdd,hrEleven,hrSmall,hrDvd⟩ := eleven_successor_row_sound hRow
    have hrTwo : r ≠ 2 := by have := Nat.odd_iff.mp hrOdd; omega
    change e % 4 = 2 at he4
    have heEq : 2 * (e / 2) = e := by omega
    change r ∣ (1 + 11 ^ (2 * (e / 2))) / 122 + 1 at hrDvd
    rw [heEq] at hrDvd
    exact (core45_near_large_eleven_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
      hYPrime (Finset.mem_filter.mp hYG).2 (dvd_refl Y) hrPrime hrTwo hrEleven hrSmall hrDvd).elim
  · exact List.mem_toFinset.mpr htSurvivor

#print axioms core45_near_eleven_half_index_of_three_nonseeds

end OMA.Erdos1052Z11NearElevenHalfIndexOfThreeNonseeds
