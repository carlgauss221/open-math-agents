import Erdos1052Z11FarEarlyElevenRefinedPairs
import Erdos1052Z11SmallSeedDivisorsAt503And2591
import Erdos1052Z11ElevenHalf613Obstruction
import Erdos1052Z11ElevenHalf641Obstruction
import Erdos1052Z11EarlySixLargeElevenHalfCases

namespace OMA.Erdos1052Z11SixLargeElevenCasesBelow1294

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEarlyElevenRefinedPairs (core45_eleven_ge_1006_at_six_large)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_eleven_half_ne_503)
open OMA.Erdos1052Z11ElevenHalf613Obstruction (core45_eleven_half_ne_613)
open OMA.Erdos1052Z11ElevenHalf641Obstruction (core45_eleven_half_ne_641)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11EarlySixLargeElevenHalfCases (early_six_large_eleven_half_cases_after_503)

/-- In either core, the count window at most eighteen exteriors and at most
six above 10^45 leaves only two eleven exponents below 1294. -/
theorem core45_eleven_cases_below_1294_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 < 1294 →
      n.factorization 11 = 1138 ∨ n.factorization 11 = 1214 := by
  dsimp only
  intro hCount hG hUpper
  have hLower := core45_eleven_ge_1006_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hCatalog := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have h503 := core45_eleven_half_ne_503 h hS hm4 he4 hb hCore
  have h613 := core45_eleven_half_ne_613 h hS hm4 he4 hb hCore
  have h641 := core45_eleven_half_ne_641 h hS hm4 he4 hb hCore
  rcases early_six_large_eleven_half_cases_after_503 hCatalog (by omega) (by omega)
      h503 h613 h641 with he | he
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Both profiles require an eleven exponent of at least 1138 in the
six-large count window. -/
theorem core45_eleven_ge_1138_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 1138 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  by_contra! he
  have hCases := core45_eleven_cases_below_1294_at_six_large h hS hm4 he4 hb hCore hCount hG (by omega)
  omega

#print axioms core45_eleven_cases_below_1294_at_six_large
#print axioms core45_eleven_ge_1138_at_six_large

end OMA.Erdos1052Z11SixLargeElevenCasesBelow1294
