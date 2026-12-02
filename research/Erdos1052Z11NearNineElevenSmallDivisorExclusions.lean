import Erdos1052Z11NearElevenSmallDivisorData
import Erdos1052Z11NearElevenSmallDivisorObstruction

namespace OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData (nearElevenSmallDivisorRows)
open OMA.Erdos1052Z11NearElevenSmallDivisorObstruction (core45_near_eleven_half_not_of_small_divisor_row)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- Each listed half-index produces a certified small nontrivial divisor of the eleven seed. -/
def excludedNearElevenHalfIndices : List ℕ :=
  nearElevenSmallDivisorRows.indices

theorem excluded_near_eleven_half_indices_size :
    excludedNearElevenHalfIndices.length = 8319 ∧ excludedNearElevenHalfIndices.Nodup :=
  ⟨nearElevenSmallDivisorRows.indices_length,nearElevenSmallDivisorRows.indices_nodup⟩

/-- The close nine-large profile avoids all the certified eleven half-indices,
regardless of how many large primes divide the normalized seed. -/
theorem core45_near_nine_eleven_half_avoids_small_divisor_rows {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → n.factorization 11 / 2 ∉ excludedNearElevenHalfIndices := by
  intro P T G hCount hNine hListed
  obtain ⟨⟨t,q⟩,hRow,hEq⟩ := List.mem_map.mp hListed
  exact (core45_near_eleven_half_not_of_small_divisor_row h hS hm4 he4 hb hCore hc hcD hCount hNine
    (nearElevenSmallDivisorRows.checked (t,q) hRow).2.2) hEq.symm

#print axioms excluded_near_eleven_half_indices_size
#print axioms core45_near_nine_eleven_half_avoids_small_divisor_rows

end OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions
