import Erdos1052Z11FarHighBinaryElevenBound
import Erdos1052Z11ElevenHalfPrimesBelow15369

namespace OMA.Erdos1052Z11FarHighElevenHalfCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinaryProfiles (core45_far_high_binary_counts_and_prime_halves)
open OMA.Erdos1052Z11FarHighBinaryElevenBound (core45_far_e_lt_15369_of_48494_le_m)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem highest_half_index : ∀ t ∈ elevenHalfPrimesBelow15369, t ≤ 7603 := by
  decide +kernel

/-- In the high binary window, the eleven half-index lies in the exact short catalog. -/
theorem core45_far_high_eleven_half_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 48494 ≤ padicValNat 2 n →
      n.factorization 11 / 2 ∈ elevenHalfPrimesBelow15369 ∧ n.factorization 11 ≤ 15206 := by
  intro P T hCount hm
  obtain ⟨_, _, _, _, htPrime⟩ :=
    core45_far_high_binary_counts_and_prime_halves h hS hm4 he4 hb hCore hAbsent hCount hm
  have he := core45_far_e_lt_15369_of_48494_le_m h hS hm4 he4 hb hCore hAbsent hCount hm
  have hMem := core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore he htPrime
  refine ⟨hMem, ?_⟩
  have hTop := highest_half_index _ hMem
  omega

#print axioms core45_far_high_eleven_half_mem

end OMA.Erdos1052Z11FarHighElevenHalfCatalog
