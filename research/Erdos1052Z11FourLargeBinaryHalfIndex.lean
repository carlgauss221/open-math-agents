import Erdos1052Z11FourLargeValuationBounds
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11FarBinaryHalfIndexExtraSieve
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11FourLargeBinaryHalfIndex

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve
  (furtherBinarySurvivors far_sixteen_binary_half_index_further_survivors)
open OMA.Erdos1052Z11FourLargeValuationBounds (core45_m_lt_9700_of_four_large)

/-- A binary valuation below 9700 has an odd prime half-index. Below 4425
it survives the existing small-divisor sieve. -/
theorem core45_binary_half_prime_cases_of_lt_9700 {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHi : padicValNat 2 n < 9700) :
    let s := padicValNat 2 n / 2
    s.Prime ∧ Odd s ∧ (s ∈ furtherBinarySurvivors ∨ 4425 ≤ s ∧ s < 4850) := by
  let s := padicValNat 2 n / 2
  change s.Prime ∧ Odd s ∧ (s ∈ furtherBinarySurvivors ∨ 4425 ≤ s ∧ s < 4850)
  obtain ⟨hmLo, hsCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  have hsPrime : s.Prime := hsCases.resolve_right (by omega)
  have hsOdd : Odd s := ⟨s / 2, by dsimp only [s]; omega⟩
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 4850 := by dsimp only [s]; omega
  refine ⟨hsPrime, hsOdd, ?_⟩
  by_cases hSieve : s < 4425
  · left
    refine (far_sixteen_binary_half_index_further_survivors hsPrime hsLo hSieve).resolve_right ?_
    rintro ⟨d, hd, hdHi, hdDvd⟩
    have hmEq : 2 * s = padicValNat 2 n := by dsimp only [s]; omega
    rw [hmEq] at hdDvd
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide +kernel))).1 hdDvd
  · exact Or.inr ⟨Nat.le_of_not_gt hSieve, hsHi⟩

/-- The half-index restriction applies to the four-large high-eleven-exponent branch. -/
theorem core45_four_large_binary_half_index_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 4 →
      Odd s ∧ (s ∈ furtherBinarySurvivors ∨ 4425 ≤ s ∧ s < 4850) := by
  dsimp only
  intro hCount hLarge
  have hmHi := core45_m_lt_9700_of_four_large h hS hm4 he4 hb hCore heLarge hCount hLarge
  exact (core45_binary_half_prime_cases_of_lt_9700 h hS hm4 he4 hb hCore hmHi).2

#print axioms core45_binary_half_prime_cases_of_lt_9700
#print axioms core45_four_large_binary_half_index_cases

end OMA.Erdos1052Z11FourLargeBinaryHalfIndex
