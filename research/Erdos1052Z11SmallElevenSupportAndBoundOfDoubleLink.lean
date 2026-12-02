import Erdos1052Z11MixedSupplierDenominatorModel
import Erdos1052Z11DoubleSophieLinkBinaryBound
import Erdos1052Z11SingleElevenThreeTailBound
import Erdos1052Z11SmallSupportThreeTailConstants
import Erdos1052Z11SeedFreePrefixAtTwenty
import Erdos1052Z11NearNineBinaryFreePrefixWithTenth
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11MixedSupplierDenominatorModel
  (core45_three_denominator_model_of_mixed_suppliers_at_twenty)
open OMA.Erdos1052Z11SingleElevenThreeTailBound
  (eleven_three_tail_cross_product_of_balance eleven_three_tail_bound_of_factored_den)
open OMA.Erdos1052Z11SmallSupportThreeTailConstants
  (eleven_le_2714_of_factored_three_tail eleven_le_2698_of_factored_three_tail)
open OMA.Erdos1052Z11SeedFreePrefixAtTwenty (core45_small_seed_count_le_at_twenty)
open OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth (core45_near_nine_binary_free_prefix_with_tenth)
open private W from Erdos1052Z11Without240283
open private core45_den_le from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 17500
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5200

/-- A binary supplier in the double block limits the small eleven support
to one prime. The three-denominator balance then bounds the eleven exponent. -/
theorem core45_small_eleven_support_and_bound_of_double_link_at_twenty {n b p q : ℕ} (negative : Bool)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let J := S.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 3 → N.card = 2 →
      p ∈ B → q ∈ N → q ∣ p + 1 → p ∣ block m negative →
      (B.filter (fun x => x ∣ block m negative)).card = 2 →
      (m = 5314 ∨ m = 5318) ∧ J.card ≤ 1 ∧ e ≤ 2714 ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 2698) := by
  intro P T G m e S J B N hCount hG hB hN hpB hqN hLink hpBlock hCard
  let C := coreWith2179742219647188991 b
  let ABlock := block m (!negative)
  let I := S.filter (fun x => x ∣ ABlock)
  let X := (2 ^ m + 1) / 5
  let L := S.filter (fun x => x ∣ X)
  let s := ∏ x ∈ J, x
  let F := ∏ x ∈ C, W x
  let D := F.den * ∏ x ∈ S, x
  let Q := (11 : ℕ) ^ e
  obtain ⟨hmCases, hI, _, _, _, _, _, hFar⟩ :=
    core45_binary_link_in_double_sophie_block_cases_at_twenty negative
      h hS hm4 he4 hb hCore hCount hG hB hN hpB hqN hLink hpBlock hCard
  change m = 5314 ∨ m = 5318 at hmCases
  change 3 ≤ I.card at hI
  have hM : m ≤ 5318 := by omega
  obtain ⟨r, _, y, _, A, hrPos, hyPos, hAPos, hDPos, _, hsPos, _, hry, _, hSeed,
    hw, hBalance⟩ := core45_three_denominator_model_of_mixed_suppliers_at_twenty
      h hS hm4 he4 hb hCore hCount hG hB hN hpB hqN hLink
  let w := padicValNat 2 (r + 1)
  let den := D * 2 ^ (w + 1)
  change 0 < D at hDPos
  change 0 < s at hsPos
  change 1 + Q = 122 * (y * s) at hSeed
  change w ≤ m - 383 at hw
  change ((A : ℚ) / (den : ℚ)) *
    ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
      (((r : ℚ) + 1) / (r : ℚ))) = 2 at hBalance
  have hwCap : w ≤ 4935 := by omega
  have hdenPos : 0 < den := Nat.mul_pos hDPos (Nat.pow_pos Nat.zero_lt_two)
  have hQPos : 0 < Q := Nat.pow_pos (by decide)
  obtain ⟨k, hk⟩ := (pow_padicValNat_dvd : (2 : ℕ) ^ w ∣ r + 1)
  have hCross := eleven_three_tail_cross_product_of_balance hdenPos hQPos hyPos hrPos hSeed hBalance
  have hPow := eleven_three_tail_bound_of_factored_den hAPos hQPos hsPos hry hSeed hCross
    (rfl : den = D * 2 ^ (w + 1)) (hk.trans (Nat.mul_comm _ _))

  have hmThree : m = 5314 ∨ m = 5318 ∨ m = 7522 := hmCases.imp_right Or.inl
  obtain ⟨hBlock, _, _, _, _⟩ := normalized_blocks_at_three_exponents hmThree
  have hAX : ABlock ∣ X := by
    change block m false * block m true = X at hBlock
    cases negative
    · rw [← hBlock]
      exact dvd_mul_left _ _
    · rw [← hBlock]
      exact dvd_mul_right _ _
  have hIL : I ⊆ L := by
    intro x hx
    obtain ⟨hxS, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, hxA.trans hAX⟩
  have hICap : I.card ≤ L.card := Finset.card_le_card hIL
  have hSeedCounts := core45_small_seed_count_le_at_twenty h hS hm4 he4 hb hCore
    hCount hG hmThree
  change ((∃ c ∈ closePrimes, c ∣ n) → L.card + J.card ≤ 4) ∧
    ((∀ c ∈ closePrimes, ¬ c ∣ n) → L.card + J.card ≤ 5) at hSeedCounts
  have hJ : J.card ≤ 1 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · have hNearCounts := hSeedCounts.1 hClose
      omega
    · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hD => hClose ⟨c, hc, hD⟩
      have hFarCounts := hSeedCounts.2 hAbsent
      have hIFar := (hFar hAbsent).1
      change 4 ≤ I.card at hIFar
      omega
  have hs45 : s ≤ 10 ^ 45 := calc
    _ ≤ ∏ _x ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _ hx =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hx)).2
    _ = 10 ^ (45 * J.card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  change e % 4 = 2 at he4
  have hFarBound (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : e ≤ 2698 := by
    have hSFar := (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore
      hAbsent hCount hG).2
    have hD639 : D ≤ 10 ^ 639 := calc
      _ ≤ 10 ^ 194 * 10 ^ 445 := Nat.mul_le_mul (core45_den_le b hb) hSFar
      _ = _ := (pow_add (10 : ℕ) 194 445).symm
    exact eleven_le_2698_of_factored_three_tail he4 hwCap hD639 hs45 hPow
  refine ⟨hmCases, hJ, ?_, hFarBound⟩
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨_, A, _, _, _, z, _, hz, hProd⟩ := core45_near_nine_binary_free_prefix_with_tenth
      h hS hm4 he4 hb hCore hc hcD hmCases hCount hG
    change (∏ x ∈ S, x) ≤ z * 10 ^ 414 at hProd
    have hSNear : (∏ x ∈ S, x) ≤ 10 ^ 452 :=
      hProd.trans ((Nat.mul_le_mul_right (10 ^ 414) hz).trans (by decide +kernel))
    have hD646 : D ≤ 10 ^ 646 := calc
      _ ≤ 10 ^ 194 * 10 ^ 452 := Nat.mul_le_mul (core45_den_le b hb) hSNear
      _ = _ := (pow_add (10 : ℕ) 194 452).symm
    exact eleven_le_2714_of_factored_three_tail he4 hwCap hD646 hs45 hPow
  · exact (hFarBound (fun c hc hd => hClose ⟨c, hc, hd⟩)).trans (by decide)

#print axioms core45_small_eleven_support_and_bound_of_double_link_at_twenty

end OMA.Erdos1052Z11SophieSourceBudget
