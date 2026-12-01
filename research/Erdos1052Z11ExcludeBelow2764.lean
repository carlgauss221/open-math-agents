import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11NoSmallBinaryDivisorBelow2764
import Erdos1052Z11NoSmallElevenBelow2764
import Erdos1052Z11SixLargeElevenCatalogAfter2764

namespace OMA.Erdos1052Z11ExcludeBelow2764

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
  (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11NoSmallBinaryDivisorBelow2764 (core45_no_small_binary_divisor_below_2764)
open OMA.Erdos1052Z11NoSmallElevenBelow2764 (core45_no_small_eleven_divisor_below_2764)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenCatalogAfter2764 (six_large_eleven_half_ge_1447)

/-- The exterior counts force a small seed divisor below this eleven exponent.
Both the binary and eleven seed cases exclude that divisor. -/
theorem core45_eleven_exponent_ge_2764_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2764 ≤ n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → 2764 ≤ n.factorization 11
  intro hCount hG
  by_contra! heHi
  obtain ⟨_, _, _, hOne, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change K.card = 1 at hOne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  obtain ⟨hxS, hxSeed⟩ := Finset.mem_filter.mp hx
  rcases hxSeed with hxBinary | hxEleven
  · exact core45_no_small_binary_divisor_below_2764 h hS hm4 he4 hb hCore
      heHi hCount hG x hxS hxBinary
  · exact core45_no_small_eleven_divisor_below_2764 h hS hm4 he4 hb hCore
      heHi hCount hG hxS hxEleven

/-- The existing index catalog removes every remaining half-index below 1447. -/
theorem core45_eleven_exponent_ge_2894_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2894 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  have he := core45_eleven_exponent_ge_2764_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have ht := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htLo := six_large_eleven_half_ge_1447 ht (by omega)
  omega

#print axioms core45_eleven_exponent_ge_2764_at_most_six_large
#print axioms core45_eleven_exponent_ge_2894_at_most_six_large

end OMA.Erdos1052Z11ExcludeBelow2764
