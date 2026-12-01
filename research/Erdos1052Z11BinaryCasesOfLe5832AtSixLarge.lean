import Erdos1052Z11BinaryCasesThrough1726
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryCasesOfLe5832AtSixLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_binary_half_ne_2591)
open OMA.Erdos1052Z11BinarySmallWitnessesThrough1294 (core45_binary_half_not_mem_small_witnesses)
open private binary_window_through_1726 from Erdos1052Z11BinaryCasesThrough1726

/-- A binary valuation at most 5832 has only three possibilities in the
six-large window, independently of the size of the eleven exponent. -/
theorem core45_binary_cases_of_le_5832_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHi : padicValNat 2 n ≤ 5832) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      padicValNat 2 n = 5114 ∨ padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 := by
  dsimp only
  intro hCount hG
  have hsHi : padicValNat 2 n / 2 ≤ 2916 := by omega
  have hs := binary_window_through_1726
    (core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG) (by omega)
    (core45_binary_half_not_mem_small_witnesses h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_2591 h hS hm4 he4 hb hCore)
    (by omega) (by omega) (by omega) (by omega)
  have hCases := (by decide +kernel : ∀ s ∈ binaryHalvesThrough1726, s ≤ 2916 →
    s = 2557 ∨ s = 2657 ∨ s = 2659) (padicValNat 2 n / 2) hs hsHi
  rcases hCases with h2557 | h2657 | h2659 <;> omega

#print axioms core45_binary_cases_of_le_5832_at_six_large

end OMA.Erdos1052Z11BinaryCasesOfLe5832AtSixLarge
