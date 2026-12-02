import Erdos1052Z11LargeNonseedOddPartShape
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LargeNonseedOddPartShape2974

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open private core45_large_nonseed_odd_part_shape_with_cap from Erdos1052Z11LargeNonseedOddPartShape

/-- An odd part below the exterior floor uses at most two available core
factors and at most eighteen factors of eleven. -/
theorem core45_large_nonseed_odd_part_shape_at_2974 {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ 25364273089539473406 →
      ∃ j A : ℕ, j ≤ 18 ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A :=
  core45_large_nonseed_odd_part_shape_with_cap (cap := 25364273089539473406) (jMax := 18)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide +kernel)

#print axioms core45_large_nonseed_odd_part_shape_at_2974

end OMA.Erdos1052Z11LargeNonseedOddPartShape2974
