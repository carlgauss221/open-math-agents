import Erdos1052Z11BinaryBound8980AtTwenty
import Erdos1052Z11BinaryDivisor6502
import Erdos1052Z11BinaryDivisor8038
import Erdos1052Z11BinaryDivisors8306To8678

namespace OMA.Erdos1052Z11ThreeBinaryCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryBound8980AtTwenty (core45_single_large_nonseed_binary_le_8980_at_twenty)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
  (singleNonseedBinaryHalvesAfterDivisors core45_single_nonseed_binary_catalog_after_divisors)
open OMA.Erdos1052Z11BinaryDivisor6502 (core45_binary_exponent_ne_6502)
open OMA.Erdos1052Z11BinaryDivisor8038 (core45_binary_exponent_ne_8038)
open OMA.Erdos1052Z11BinaryDivisors8306To8678 (core45_binary_exponent_not_8306_8486_8678)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

private theorem binary_halves_at_most4490 :
    singleNonseedBinaryHalvesAfterDivisors.filter (fun s => decide (s ≤ 4490)) =
      [2657, 2659, 3251, 3761, 4019, 4153, 4243, 4339] := by
  decide +kernel

/-- In this exterior profile the binary exponent has three possibilities. -/
theorem core45_single_large_nonseed_three_binary_cases_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → m = 5314 ∨ m = 5318 ∨ m = 7522 := by
  intro P T G m e N hCount hG hOne
  have hm : m ≤ 8980 := core45_single_large_nonseed_binary_le_8980_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hCat := (core45_single_nonseed_binary_catalog_after_divisors
    h hS hm4 he4 hb hCore hCount hG hOne).1
  have hFiltered : m / 2 ∈ singleNonseedBinaryHalvesAfterDivisors.filter
      (fun s => decide (s ≤ 4490)) :=
    List.mem_filter.mpr ⟨hCat, decide_eq_true (by omega)⟩
  rw [binary_halves_at_most4490] at hFiltered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFiltered
  have h6502 : m ≠ 6502 := core45_binary_exponent_ne_6502 h hS hm4 he4 hb hCore
  have h8038 : m ≠ 8038 := core45_binary_exponent_ne_8038 h hS hm4 he4 hb hCore
  have ⟨h8306, h8486, h8678⟩ := core45_binary_exponent_not_8306_8486_8678 h hS hm4 he4 hb hCore
  change m ≠ 8306 at h8306
  change m ≠ 8486 at h8486
  change m ≠ 8678 at h8678
  change m % 4 = 2 at hm4
  omega

#print axioms core45_single_large_nonseed_three_binary_cases_at_twenty

end OMA.Erdos1052Z11ThreeBinaryCasesAtTwenty
