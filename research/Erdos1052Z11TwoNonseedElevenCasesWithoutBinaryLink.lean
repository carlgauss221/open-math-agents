import Erdos1052Z11ThreeBinaryAbsorptionAtTwenty
import Erdos1052Z11OneSupportDenominatorBound
import Erdos1052Z11TwoNonseedElevenBoundConstants
import Erdos1052Z11TwoNonseedBinaryCasesWithoutBinaryLink

namespace OMA.Erdos1052Z11TwoNonseedElevenCasesWithoutBinaryLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeBinaryAbsorptionAtTwenty
  (core45_four_denominator_model_with_three_binary_at_twenty)
open OMA.Erdos1052Z11OneSupportDenominatorBound (one_of_two_tail_denominators_lt)
open OMA.Erdos1052Z11TwoNonseedElevenBoundConstants
  (twoNonseedDenominatorScale eleven_cases_of_one_support_bound)
open OMA.Erdos1052Z11TwoNonseedBinaryCasesWithoutBinaryLink
  (core45_three_binary_one_eleven_without_binary_link_at_twenty
    core45_two_large_nonseed_binary_cases_without_binary_link_at_twenty)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1000

/-- The sole large eleven factor bounds the eleven exponent in each of the
three binary cases, with two large nonseeds and no binary supplier. -/
theorem core45_two_large_nonseed_eleven_cases_without_binary_link_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 2 →
      (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
      (m = 5314 ∧ e ≤ 8874) ∨ (m = 5318 ∧ e ≤ 8878) ∨ (m = 7522 ∧ e ≤ 11426) := by
  intro P T G m e B N hCount hG hN hNoBinary
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let J := S.filter (fun p => p ∣ Y)
  let R := (∏ p ∈ C ∪ S, W p) * (W (2 ^ m) * ∏ p ∈ B, W p)
  let D := insert (11 ^ e) (G \ B)
  obtain ⟨hB, hE⟩ := core45_three_binary_one_eleven_without_binary_link_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN hNoBinary
  change E.card = 1 at hE
  have hm := (core45_two_large_nonseed_binary_cases_without_binary_link_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN hNoBinary).2
  obtain ⟨hD, hPos, hR, hDen, hBalance, hED, hSeed, hs⟩ :=
    core45_four_denominator_model_with_three_binary_at_twenty h hS hm4 he4 hb hCore hCount hG hB
  change D.card = 4 at hD
  change ∀ p ∈ D, 0 < p at hPos
  change 0 ≤ R at hR
  change R.den ≤ 10 ^ 697 * 2 ^ (m - 382) at hDen
  change R * (∏ p ∈ D, W p) = 2 at hBalance
  change E ⊆ D.erase (11 ^ e) at hED
  change 1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) at hSeed
  obtain ⟨y, hY⟩ := Finset.card_eq_one.mp hE
  rw [hY, Finset.prod_singleton] at hSeed
  have hy := hED (hY.symm ▸ Finset.mem_singleton_self y)
  have hPowPos : 0 < (10 : ℕ) ^ 697 * 2 ^ (m - 382) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hScale : 1022 * R.den < twoNonseedDenominatorScale m :=
    (Nat.mul_le_mul_left _ hDen).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide : 1022 < 1023) hPowPos)
  have hFirst : 11 ^ e ∈ D := Finset.mem_insert_self _ _
  exact eleven_cases_of_one_support_bound hm he4 hSeed hs
    (one_of_two_tail_denominators_lt hD hFirst hy hPos hR hScale hBalance)

#print axioms core45_two_large_nonseed_eleven_cases_without_binary_link_at_twenty

end OMA.Erdos1052Z11TwoNonseedElevenCasesWithoutBinaryLink
