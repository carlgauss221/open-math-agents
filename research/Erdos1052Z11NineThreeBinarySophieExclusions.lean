import Erdos1052Z11NineThreeBinarySophieSign
import Erdos1052Z11NineThreeBinarySophiePairData

namespace OMA.Erdos1052Z11NineThreeBinarySophieExclusions

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeBinarySophieSign
  (core45_nine_three_binary_sophie_prime_sign sophie_block_not_prime_of_checked_successor)
open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock pair_check_sound)
open OMA.Erdos1052Z11NineThreeBinarySophiePairData (pairedSophieRows pairedSophieIndices)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- The 1222 paired successor obstructions exclude these half-indices in both profiles. -/
theorem core45_nine_three_binary_avoids_paired_successor_rows {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → B.card = 3 → s ∉ pairedSophieIndices := by
  intro P T G m s X B hCount hNine hThree hListed
  obtain ⟨rMinus,rPlus,hPair⟩ := pairedSophieRows.exists_pair_of_mem_indexSet hListed
  obtain ⟨hMinus,hPlus⟩ := pair_check_sound hPair
  obtain ⟨hDvd,hPrime⟩ :=
    core45_nine_three_binary_sophie_prime_sign h hS hm4 he4 hb hCore hCount hNine hThree
  exact hPrime.elim
    (sophie_block_not_prime_of_checked_successor h hS hm4 he4 hb hCore (hDvd false) hMinus)
    (sophie_block_not_prime_of_checked_successor h hS hm4 he4 hb hCore (hDvd true) hPlus)

#print axioms core45_nine_three_binary_avoids_paired_successor_rows

end OMA.Erdos1052Z11NineThreeBinarySophieExclusions
