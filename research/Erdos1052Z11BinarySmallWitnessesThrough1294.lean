import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11SeedIndexDataThrough1294

namespace OMA.Erdos1052Z11BinarySmallWitnessesThrough1294

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)

set_option exponentiation.threshold 8500

-- The candidate divisors supplied by FactorDB are checked arithmetically below.
private def witnessRows : List (ℕ × ℕ) :=
  [(2897, 1814386872997138213), (2971, 309222504868441),
    (3011, 1838247862229), (3083, 4680277611337),
    (3217, 4163542550985749), (3251, 4283689119129244189),
    (3373, 11141233576769), (3677, 1134106287793),
    (3917, 10314912126759875021), (3989, 2400870079592861),
    (4019, 1006649106109), (4021, 11010803227108352729)]

/-- Indices for which the normalized binary seed has a nontrivial divisor
below the common exterior floor. -/
def binarySmallWitnessHalves : List ℕ := witnessRows.map Prod.fst

private theorem witness_rows_checked :
    witnessRows.all (fun (s, d) =>
      decide (1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ (2 * s) + 1) / 5)) = true := by
  decide +kernel

/-- None of the indices with checked small divisors can occur at either
45-prime core. -/
theorem core45_binary_half_not_mem_small_witnesses {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n / 2 ∉ binarySmallWitnessHalves := by
  intro hIndex
  obtain ⟨⟨s, d⟩, hRow, hs⟩ := List.mem_map.mp hIndex
  change s = padicValNat 2 n / 2 at hs
  have hExp : padicValNat 2 n = 2 * s := by omega
  have hChecked := List.all_eq_true.mp witness_rows_checked (s, d) hRow
  obtain ⟨hdLo, hdHi, hdDvd⟩ :
      1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 :=
    of_decide_eq_true hChecked
  have hNo := (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hdLo hdHi).1
  rw [hExp] at hNo
  exact hNo hdDvd

/-- The checked small divisors and the additional index exclusions leave
three half-indices in the restricted window. -/
theorem binary_halves_through_1294_cases_of_exclusions {s : ℕ}
    (hCatalog : s ∈ binaryHalvesThrough1294) (hSmall : s ∉ binarySmallWitnessHalves)
    (h3389 : s ≠ 3389) (h3533 : s ≠ 3533) (h3613 : s ≠ 3613) (hHi : s < 3733) :
    s = 2557 ∨ s = 2657 ∨ s = 2659 := by
  have hCheck : binaryHalvesThrough1294.all (fun t =>
      decide (t ∉ binarySmallWitnessHalves → t ≠ 3389 → t ≠ 3533 → t ≠ 3613 →
        t < 3733 → t = 2557 ∨ t = 2657 ∨ t = 2659)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck s hCatalog)) hSmall h3389 h3533 h3613 hHi

#print axioms core45_binary_half_not_mem_small_witnesses
#print axioms binary_halves_through_1294_cases_of_exclusions

end OMA.Erdos1052Z11BinarySmallWitnessesThrough1294
