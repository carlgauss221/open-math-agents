import Erdos1052Z11NearSixteenExcludeHighBinary
import Erdos1052Z11NearSixteenNoBinarySquare
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarBinaryHalfIndexSieve

namespace OMA.Erdos1052Z11NearSixteenLowHalfIndices

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenExcludeHighBinary (core45_near_sixteen_binary_lt_5700)
open OMA.Erdos1052Z11NearSixteenNoBinarySquare (core45_near_sixteen_prime_half_indices)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarBinaryHalfIndexSieve
  (binarySurvivors far_sixteen_binary_half_index_survivors)

/-- Binary half-indices below 2850 left by the normalized-seed sieve. -/
def nearLowBinarySurvivors : Finset ℕ := {2557, 2591, 2657, 2659, 2693, 2797}

/-- At the sixteen-exterior cap, only six binary half-indices remain in the close profiles. -/
theorem core45_near_sixteen_low_half_indices {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      padicValNat 2 n / 2 ∈ nearLowBinarySurvivors := by
  dsimp only
  intro hCount
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmHi := core45_near_sixteen_binary_lt_5700 h hS hm4 he4 hb hCore hc hcD hCount
  have hs := (core45_near_sixteen_prime_half_indices h hS hm4 he4 hb hCore hc hcD hCount).1
  have hmEq : 2 * (padicValNat 2 n / 2) = padicValNat 2 n := by omega
  have hSurvives : padicValNat 2 n / 2 ∈ binarySurvivors := by
    refine (far_sixteen_binary_half_index_survivors hs (by omega) (by omega)).resolve_right ?_
    rintro ⟨d, hd, hdHi, hdDiv⟩
    rw [hmEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide))).1 hdDiv
  have hFilter : ∀ s ∈ binarySurvivors, s < 2850 → s ∈ nearLowBinarySurvivors := by decide +kernel
  exact hFilter _ hSurvives (by omega)

/-- The largest remaining half-index gives a binary exponent at most 5594. -/
theorem core45_near_sixteen_binary_le_5594 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n ≤ 5594 := by
  dsimp only
  intro hCount
  have hMem := core45_near_sixteen_low_half_indices h hS hm4 he4 hb hCore hc hcD hCount
  have hCap : ∀ s ∈ nearLowBinarySurvivors, s ≤ 2797 := by decide +kernel
  have hUpper := hCap _ hMem
  omega

/-- Binary half-indices that survive the two further divisor checks. -/
def nearRefinedLowBinarySurvivors : Finset ℕ := {2557, 2591, 2657, 2659}

set_option exponentiation.threshold 5594 in
private theorem refined_or_small_divisor {s : ℕ} (hs : s ∈ nearLowBinarySurvivors) :
    s ∈ nearRefinedLowBinarySurvivors ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  have hCases : ∀ s ∈ nearLowBinarySurvivors,
      s ∈ nearRefinedLowBinarySurvivors ∨ s = 2693 ∨ s = 2797 := by decide +kernel
  rcases hCases s hs with hKeep | rfl | rfl
  · exact Or.inl hKeep
  · exact Or.inr ⟨6185527958513, by decide, by decide, by decide +kernel⟩
  · exact Or.inr ⟨3448145054608756273, by decide, by decide, by decide +kernel⟩

/-- Two additional divisor certificates reduce the close profiles to four binary half-indices. -/
theorem core45_near_sixteen_refined_low_half_indices {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      padicValNat 2 n / 2 ∈ nearRefinedLowBinarySurvivors := by
  dsimp only
  intro hCount
  have hMem := core45_near_sixteen_low_half_indices h hS hm4 he4 hb hCore hc hcD hCount
  have hmEq : 2 * (padicValNat 2 n / 2) = padicValNat 2 n := by omega
  refine (refined_or_small_divisor hMem).resolve_right ?_
  rintro ⟨d, hd, hdHi, hdDiv⟩
  rw [hmEq] at hdDiv
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
    (hdHi.trans_le (by decide))).1 hdDiv

/-- The refined half-index set gives a binary exponent at most 5318. -/
theorem core45_near_sixteen_binary_le_5318 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n ≤ 5318 := by
  dsimp only
  intro hCount
  have hMem := core45_near_sixteen_refined_low_half_indices h hS hm4 he4 hb hCore hc hcD hCount
  have hCap : ∀ s ∈ nearRefinedLowBinarySurvivors, s ≤ 2659 := by decide +kernel
  have hUpper := hCap _ hMem
  omega

#print axioms core45_near_sixteen_low_half_indices
#print axioms core45_near_sixteen_binary_le_5594
#print axioms core45_near_sixteen_refined_low_half_indices
#print axioms core45_near_sixteen_binary_le_5318

end OMA.Erdos1052Z11NearSixteenLowHalfIndices
