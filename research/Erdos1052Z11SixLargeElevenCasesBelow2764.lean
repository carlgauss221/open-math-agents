import Erdos1052Z11ExcludeSixLargeBelow2362
import Erdos1052Z11SixLargeElevenCatalogBelow2764
import Erdos1052Z11SmallElevenDivisorsBelow2764

namespace OMA.Erdos1052Z11SixLargeElevenCasesBelow2764

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeSixLargeBelow2362 (core45_eleven_ge_2362_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenCatalogBelow2764 (six_large_eleven_half_cases_between_1181_and_1382)
open OMA.Erdos1052Z11SmallElevenDivisorsBelow2764 (core45_eleven_half_ne_1283 core45_eleven_half_ne_1361)

/-- Only four eleven exponents remain below 2764 in the six-large window. -/
theorem core45_eleven_cases_below_2764_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      n.factorization 11 = 2362 ∨ n.factorization 11 = 2446 ∨
      n.factorization 11 = 2458 ∨ n.factorization 11 = 2558 := by
  dsimp only
  intro hCount hG
  have heLo := core45_eleven_ge_2362_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htMem := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  rcases six_large_eleven_half_cases_between_1181_and_1382 htMem (by omega) (by omega) with
    ht | ht | ht | ht | ht | ht
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact (core45_eleven_half_ne_1283 h hS hm4 he4 hb hCore ht).elim
  · exact (core45_eleven_half_ne_1361 h hS hm4 he4 hb hCore ht).elim

#print axioms core45_eleven_cases_below_2764_at_six_large

end OMA.Erdos1052Z11SixLargeElevenCasesBelow2764
