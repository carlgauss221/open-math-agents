import Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
import Erdos1052Z11SingleNonseedBinaryCasesAtTwenty

namespace OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
  (binaryExponentsExcludedByDivisors2974 core45_binary_exponents_excluded_by_seed_divisors_2974)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAtTwenty (singleNonseedBinaryHalves singleNonseedFarBinaryHalves)
open OMA.Erdos1052Z11SingleNonseedBinaryCasesAtTwenty (core45_single_nonseed_binary_cases_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

def singleNonseedBinaryHalvesAfterDivisors : List ℕ :=
  singleNonseedBinaryHalves.filter (fun s => decide (2 * s ∉ binaryExponentsExcludedByDivisors2974))

def singleNonseedFarBinaryHalvesAfterDivisors : List ℕ :=
  singleNonseedFarBinaryHalves.filter (fun s => decide (2 * s ∉ binaryExponentsExcludedByDivisors2974))

theorem single_nonseed_binary_halves_after_divisors_count :
    singleNonseedBinaryHalvesAfterDivisors.length = 176 := by decide +kernel

theorem single_nonseed_far_binary_halves_after_divisors_count :
    singleNonseedFarBinaryHalvesAfterDivisors.length = 148 := by decide +kernel

/-- The six binary seed divisors refine both finite catalogs uniformly in
the eleven exponent. -/
theorem core45_single_nonseed_binary_catalog_after_divisors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      m / 2 ∈ singleNonseedBinaryHalvesAfterDivisors ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → m / 2 ∈ singleNonseedFarBinaryHalvesAfterDivisors) := by
  intro P T G m e N hCount hG hN
  obtain ⟨⟨hm, _⟩, hFar⟩ :=
    core45_single_nonseed_binary_cases_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  have hmAvoid := core45_binary_exponents_excluded_by_seed_divisors_2974 h hS hm4 he4 hb hCore
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  have hAllow : 2 * (m / 2) ∉ binaryExponentsExcludedByDivisors2974 := by
    rw [hmEq]
    exact hmAvoid
  exact ⟨List.mem_filter.mpr ⟨hm, decide_eq_true hAllow⟩,
    fun hAbsent => List.mem_filter.mpr ⟨(hFar hAbsent).1, decide_eq_true hAllow⟩⟩

#print axioms single_nonseed_binary_halves_after_divisors_count
#print axioms single_nonseed_far_binary_halves_after_divisors_count
#print axioms core45_single_nonseed_binary_catalog_after_divisors

end OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
