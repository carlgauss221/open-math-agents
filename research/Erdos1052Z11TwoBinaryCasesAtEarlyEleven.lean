import Erdos1052Z11BinaryDivisor6502
import Erdos1052Z11SingleNonseedWeightCut2998And3022AtTwenty
import Erdos1052Z11SmallBinaryWeight989AtTwenty
import Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds

namespace OMA.Erdos1052Z11TwoBinaryCasesAtEarlyEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SmallBinaryWeight989AtTwenty (core45_six_large_small_weight_le_989_at_twenty)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
  (singleNonseedBinaryHalvesAfterDivisors core45_single_nonseed_binary_catalog_after_divisors)
open OMA.Erdos1052Z11BinaryDivisor6502 (core45_binary_exponent_ne_6502)
open OMA.Erdos1052Z11SingleNonseedWeightCut2998And3022AtTwenty
  (core45_single_nonseed_early_eleven_weights_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private theorem early_binary_half_catalog :
    singleNonseedBinaryHalvesAfterDivisors.filter (fun s => decide (s ≤ 3299)) =
      [2657, 2659, 3251] := by
  decide +kernel

/-- The two remaining early eleven exponents both force the binary
exponent to be 5314 or 5318 in the twenty-exterior profile. -/
theorem core45_two_binary_cases_at_early_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2998 ∨ n.factorization 11 = 3022) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (m = 5314 ∨ m = 5318) ∧ W ≤ 989 ∧
        ∃ r, let w := padicValNat 2 (r + 1)
          N = {r} ∧ 3941 ≤ w ∧ w ≤ 4934 ∧ m = W + 384 + w := by
  intro P T S G m e N W hCount hG hOne
  obtain ⟨r, hrN, hCases, _⟩ :=
    core45_single_nonseed_early_eleven_weights_at_twenty h hS hm4 he4 hb hCore he hCount hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change (e = 2998 ∧ w ≤ 5184) ∨ (e = 3022 ∧ w ≤ 5225) at hCases
  have hwCap : w ≤ 5225 := by rcases hCases with ⟨_, hw⟩ | ⟨_, hw⟩ <;> omega
  have hW : W ≤ 989 :=
    (core45_six_large_small_weight_le_989_at_twenty h hS hm4 he4 hb hCore hCount hG).1
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hWeight
  rw [hG, hOne, hrN, Finset.sum_singleton] at hWeight
  change m = W + (6 - 1) + w + 379 at hWeight
  have hmEq : m = W + 384 + w := by omega
  have hmBound : m ≤ 6598 := by omega
  have hsMem := (core45_single_nonseed_binary_catalog_after_divisors h hS hm4 he4 hb hCore
    hCount hG hOne).1
  have hsFiltered : m / 2 ∈ singleNonseedBinaryHalvesAfterDivisors.filter
      (fun s => decide (s ≤ 3299)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true (by omega)⟩
  rw [early_binary_half_catalog] at hsFiltered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsFiltered
  have hmNe : m ≠ 6502 := core45_binary_exponent_ne_6502 h hS hm4 he4 hb hCore
  change m % 4 = 2 at hm4
  have hmCases : m = 5314 ∨ m = 5318 := by omega
  exact ⟨hmCases, hW, r, hrN, by omega, by omega, hmEq⟩

#print axioms core45_two_binary_cases_at_early_eleven

end OMA.Erdos1052Z11TwoBinaryCasesAtEarlyEleven
