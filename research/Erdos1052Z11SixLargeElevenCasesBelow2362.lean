import Erdos1052Z11ExcludeSixLargeThrough1726
import Erdos1052Z11SixLargeElevenCatalogBelow2362
import Erdos1052Z11SmallElevenDivisorsBelow2362

namespace OMA.Erdos1052Z11SixLargeElevenCasesBelow2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeSixLargeThrough1726 (core45_eleven_ge_1906_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenCatalogBelow2362 (six_large_eleven_half_cases_between_953_and_1181)
open OMA.Erdos1052Z11SmallElevenDivisorsBelow2362 (core45_eleven_half_ne_1061 core45_eleven_half_ne_1097)

/-- Only 1906 and 1954 remain below 2362 in the six-large window. -/
theorem core45_eleven_cases_below_2362_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      n.factorization 11 = 1906 ∨ n.factorization 11 = 1954 := by
  dsimp only
  intro hCount hG
  have heLo := core45_eleven_ge_1906_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htMem := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  rcases six_large_eleven_half_cases_between_953_and_1181 htMem (by omega) (by omega) with
    ht | ht | ht | ht
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact (core45_eleven_half_ne_1061 h hS hm4 he4 hb hCore ht).elim
  · exact (core45_eleven_half_ne_1097 h hS hm4 he4 hb hCore ht).elim

#print axioms core45_eleven_cases_below_2362_at_six_large

end OMA.Erdos1052Z11SixLargeElevenCasesBelow2362
