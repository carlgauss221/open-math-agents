import Erdos1052Z11NearExteriorGapData
import Erdos1052Z11OddSupportAndSecondExterior

namespace OMA.Erdos1052Z11NearExactTenBaseCount

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)

/-- The close prime accounts for one prime outside the original core. -/
theorem near_count_sub_after_close {P : Finset ℕ} {b c : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hcP : c ∈ P) :
    (P \ insert c (coreWith2179742219647188991 b)).card + 1 =
      (P \ coreWith2179742219647188991 b).card := by
  have hcOut := (near_core_data hb hc).1
  have hcExterior := Finset.mem_sdiff.mpr ⟨hcP, hcOut⟩
  rw [Finset.sdiff_insert, Finset.card_erase_of_mem hcExterior]
  have hPositive := Finset.card_pos.mpr ⟨c, hcExterior⟩
  omega

/-- Inserting a close prime yields a core of even cardinality, leaving an odd
number of simple primes outside it. -/
theorem near_exterior_card_odd_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hcP : c ∈ P) :
    (P \ insert c (coreWith2179742219647188991 b)).card % 2 = 1 := by
  have hCheck : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by
    decide +kernel
  have hSize : (insert c (coreWith2179742219647188991 b)).card = 46 := by
    rw [Finset.card_insert_of_notMem (near_core_data hb hc).1, hCheck b hb]
  have hCount := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hcP hCore)
  have hOdd := card_odd_of_balance hP E hm4 he4
  omega

end OMA.Erdos1052Z11NearExactTenBaseCount
