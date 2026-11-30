import Erdos1052Z11FiveLargeBinaryHalfIndexSieve
import Erdos1052Z11FiveLargeBinaryValuationBound
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
  (binarySurvivors9751 nearBinarySurvivors8063 binary_half_index_survives_or_has_small_divisor)
open OMA.Erdos1052Z11FiveLargeBinaryValuationBound
  (core45_m_lt_19502_of_five_large core45_near_m_lt_16126_of_five_large)

/-- Below 19502 the binary valuation has a half-index in the finite sieve. -/
theorem core45_binary_half_index_mem_of_lt_19502 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHi : padicValNat 2 n < 19502) :
    padicValNat 2 n / 2 ∈ binarySurvivors9751 := by
  let s := padicValNat 2 n / 2
  change s ∈ binarySurvivors9751
  obtain ⟨hmLo, hsCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  have hsPrime : s.Prime := hsCases.resolve_right (by omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 9751 := by dsimp only [s]; omega
  refine (binary_half_index_survives_or_has_small_divisor hsPrime hsLo hsHi).resolve_right ?_
  rintro ⟨d, hd, hdHi, hdDvd⟩
  have hmEq : 2 * s = padicValNat 2 n := by dsimp only [s]; omega
  rw [hmEq] at hdDvd
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
    (hdHi.trans_le (by decide +kernel))).1 hdDvd

/-- The high eleven branch with five large exteriors restricts the half-index
to the 122-entry catalog. -/
theorem core45_five_large_binary_half_index_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ binarySurvivors9751 := by
  dsimp only
  intro hCount hGCount
  have hmHi := core45_m_lt_19502_of_five_large h hS hm4 he4 hb hCore heLarge hCount hGCount
  exact core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore hmHi

/-- A close prime shrinks the same catalog to 89 entries. -/
theorem core45_near_five_large_binary_half_index_mem {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ nearBinarySurvivors8063 := by
  dsimp only
  intro hCount hGCount
  have hmHi := core45_near_m_lt_16126_of_five_large h hS hm4 he4 hb hCore hc hcD heLarge hCount hGCount
  refine Finset.mem_filter.mpr ⟨core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore
    (by omega), ?_⟩
  omega

#print axioms core45_binary_half_index_mem_of_lt_19502
#print axioms core45_five_large_binary_half_index_mem
#print axioms core45_near_five_large_binary_half_index_mem

end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases
