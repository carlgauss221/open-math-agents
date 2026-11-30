import Erdos1052Z11CompositeBinaryHalfFactors
import Erdos1052Z11FourSophieBinaryBlocks
import Erdos1052Z11SixLargeOfFourBinaryBlocks

namespace OMA.Erdos1052Z11PrimeBinaryHalfAtFiveLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeBinaryHalfFactors (core45_composite_binary_half_factors)
open OMA.Erdos1052Z11FourSophieBinaryBlocks (binary_seed_four_sophie_blocks)
open OMA.Erdos1052Z11SixLargeOfFourBinaryBlocks (core45_six_large_of_four_binary_blocks)

/-- In the high eleven case, a composite binary half-index forces six large
exterior primes, including when the half-index is a prime square. -/
theorem core45_prime_binary_half_at_five_large_high_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → (padicValNat 2 n / 2).Prime := by
  dsimp only
  intro hCount hGCount
  by_contra hComposite
  obtain ⟨p, q, hm, _, hpOdd, hqOdd, hpLo, hqLo⟩ :=
    core45_composite_binary_half_factors h hS hm4 he4 hb hCore hComposite
  obtain ⟨D, hLen, hProd, hBig⟩ := binary_seed_four_sophie_blocks hpOdd hqOdd hpLo hqLo
  have hSeed : D.prod = (2 ^ padicValNat 2 n + 1) / 5 := by rw [hm, hProd]
  have hSix := core45_six_large_of_four_binary_blocks h hS hm4 he4 hb hCore
    heLarge hCount hLen hSeed hBig
  exact (by decide : ¬ 6 ≤ (5 : ℕ)) (hSix.trans hGCount)

#print axioms core45_prime_binary_half_at_five_large_high_eleven

end OMA.Erdos1052Z11PrimeBinaryHalfAtFiveLarge
