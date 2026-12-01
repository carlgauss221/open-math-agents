import Erdos1052Z11Core45SmallSeedHeavyLinkAt2362OfChecks
import Erdos1052Z11HighSmallExteriorCatalogChecks

namespace OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HighSmallExteriorCatalog (high_small_exterior_rows_checked)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- At eleven exponent 2362 and either listed binary half-index, a small
seed divisor can only supply small exteriors of binary successor weight below 90. -/
theorem core45_small_seed_successor_weight_lt_90_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    e = 2362 → (m / 2 = 2657 ∨ m / 2 = 2659) →
      ∀ x ∈ S, (x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) →
      ∀ p ∈ S, p ∣ x + 1 → padicValNat 2 (p + 1) < 90 :=
  core45_small_seed_successor_weight_lt_90_at_2362_of_checks high_small_exterior_rows_checked
    h hS hm4 he4 hb hCore

#print axioms core45_small_seed_successor_weight_lt_90_at_2362

end OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362
