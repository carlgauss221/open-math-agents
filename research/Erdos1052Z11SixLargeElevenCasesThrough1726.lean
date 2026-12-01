import Erdos1052Z11ExcludeSixLargeThrough1294
import Erdos1052Z11SixLargeElevenCatalogThrough1726
import Erdos1052Z11SmallElevenDivisorsThrough1726
import Erdos1052Z11ElevenHalf827Obstruction

namespace OMA.Erdos1052Z11SixLargeElevenCasesThrough1726

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeSixLargeThrough1294 (core45_eleven_ge_1574_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenCatalogThrough1726 (six_large_eleven_half_cases_through_863)
open OMA.Erdos1052Z11SmallElevenDivisorsThrough1726
  (core45_eleven_half_ne_811 core45_eleven_half_ne_839 core45_eleven_half_ne_863)
open OMA.Erdos1052Z11ElevenHalf827Obstruction (core45_eleven_half_ne_827)

/-- In either core with at most eighteen exterior primes and at most six
above 10^45, the eleven exponent through 1726 has only three possibilities. -/
theorem core45_eleven_cases_through_1726_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      n.factorization 11 = 1574 ∨ n.factorization 11 = 1646 ∨ n.factorization 11 = 1658 := by
  dsimp only
  intro hCount hG
  have heLo := core45_eleven_ge_1574_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htMem := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  rcases six_large_eleven_half_cases_through_863 htMem (by omega) (by omega) with
    ht | ht | ht | ht | ht | ht | ht
  · exact Or.inl (by omega)
  · exact (core45_eleven_half_ne_811 h hS hm4 he4 hb hCore ht).elim
  · exact Or.inr (Or.inl (by omega))
  · exact (core45_eleven_half_ne_827 h hS hm4 he4 hb hCore ht).elim
  · exact Or.inr (Or.inr (by omega))
  · exact (core45_eleven_half_ne_839 h hS hm4 he4 hb hCore ht).elim
  · exact (core45_eleven_half_ne_863 h hS hm4 he4 hb hCore ht).elim

#print axioms core45_eleven_cases_through_1726_at_six_large

end OMA.Erdos1052Z11SixLargeElevenCasesThrough1726
