import Erdos1052Z11TwoBinaryFreeBlockBudgetOfFreeSuccessor
import Erdos1052Z11NearNineBinaryFreePrefixWithTenth
import Erdos1052Z11NearTwoBinaryFreeBlockArithmetic
import Erdos1052Z11SmallBinarySupportAtThreeExponents
import Erdos1052Z11SophieNoLinkArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinaryFreeSuccessorExclusionAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryFreeBlockBudgetOfFreeSuccessor
  (core45_two_binary_free_block_budget_of_free_successor_at_twenty)
open OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth
  (core45_near_nine_binary_free_prefix_with_tenth)
open OMA.Erdos1052Z11NearTwoBinaryFreeBlockArithmetic (near_two_binary_free_block_impossible)
open OMA.Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty (early_binary_free_block_weight_le_173)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SophieSourceBudget
  (block exteriorFloor core45_small_binary_support_le_five_at_twenty core45_free_product_le)
open private free from Erdos1052Z11Core45FarSieveData
open private one_large_at_7522_impossible from Erdos1052Z11SophieNoLinkArithmetic

set_option maxRecDepth 17000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1500

/-- Each of the two large binary seed factors has a large recipient
when the binary exponent lies in the three-exponent catalog. -/
theorem core45_two_binary_free_successor_impossible_at_twenty {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → q ∈ B → (∀ u ∈ G, ¬ u ∣ q + 1) → False := by
  intro P T G m X B hCount hG hB hqB hNoQ
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let L := S.filter (fun p => p ∣ X)
  obtain ⟨negative, s, a, hBlock, hIProd, hRest, ha, hBounds⟩ :=
    core45_two_binary_free_block_budget_of_free_successor_at_twenty
      h hS hm4 he4 hb hCore hmCases hCount hG hB hqB hNoQ
  let I := L.filter (fun p => p ∣ s)
  change block m negative = q * s at hBlock
  change (∏ p ∈ I, p) = s at hIProd
  change (L \ I).Nonempty at hRest
  have hLS : L ⊆ S := Finset.filter_subset _ _
  have hIL : I ⊆ L := Finset.filter_subset _ _
  have hIS : I ⊆ S := hIL.trans hLS
  have hLCard : L.card ≤ 5 :=
    core45_small_binary_support_le_five_at_twenty h hS hm4 he4 hb hCore hmCases hCount hG
  have hICards := Finset.card_sdiff_add_card_eq_card hIL
  change (L \ I).card + I.card = L.card at hICards
  have hOutside := Finset.card_pos.mpr hRest
  have hICard : I.card ≤ 4 := by omega
  have small_product {U : Finset ℕ} {k : ℕ} (hUS : U ⊆ S) (hK : U.card ≤ k) :
      (∏ p ∈ U, p) ≤ 10 ^ (45 * k) := calc
    _ ≤ ∏ _p ∈ U, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _p hp =>
      (Finset.mem_filter.mp (hUS hp)).2
    _ = 10 ^ (45 * U.card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hK)
  have hs : s ≤ 10 ^ 180 := hIProd.symm.le.trans (small_product hIS hICard)
  have hD := core45_free_product_le b hb
  obtain ⟨t, ht⟩ := hRest
  obtain ⟨htFloor, hLinked⟩ := hBounds t ht
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hmCases
  have hm : m = 5314 ∨ m = 5318 := by
    refine (or_assoc.mpr hmCases).resolve_right ?_
    intro hm7522
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 503 :=
      (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
    have hBlockLe : block m negative ≤ block m negative * t :=
      Nat.le_mul_of_pos_right _ ((by decide : 0 < exteriorFloor).trans_le htFloor)
    have hSingle : block m negative < 2 * (∏ p ∈ free b, p) * 10 ^ 503 * 11 ^ a :=
      (hBlockLe.trans_lt hLinked).trans_le
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hProd))
    rw [hm7522] at hBlock hSingle
    exact one_large_at_7522_impossible (cap := 503) (k := 0) negative hD le_rfl
      (hs.trans (by decide +kernel)) hBlock ha (by simpa only [Nat.pow_zero, Nat.mul_one] using hSingle)
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨hSCard, A, hAS, hACard, hFree, z, hzS, hz, hProd⟩ :=
      core45_near_nine_binary_free_prefix_with_tenth h hS hm4 he4 hb hCore hc hcD hm hCount hG
    change A ⊆ S at hAS
    change z ∈ S \ A at hzS
    change (∏ p ∈ S, p) ≤ z * 10 ^ 414 at hProd
    have hCases : s ≤ 5000001 * 10 ^ 166 ∨
        block m negative * z < 2 * (∏ p ∈ free b, p) * (∏ p ∈ S, p) * 11 ^ a := by
      by_cases hzL : z ∈ L
      · by_cases hzI : z ∈ I
        · left
          have hCard : (I.erase z).card ≤ 3 := by
            rw [Finset.card_erase_of_mem hzI]
            omega
          have hSub := (Finset.erase_subset z I).trans hIS
          have hOtherProd : (∏ p ∈ I.erase z, p) ≤ 10 ^ 135 := small_product hSub hCard
          calc
            s = z * ∏ p ∈ I.erase z, p :=
              hIProd.symm.trans (Finset.mul_prod_erase I (fun x => x) hzI).symm
            _ ≤ (5000001 * 10 ^ 31) * 10 ^ 135 := Nat.mul_le_mul hz hOtherProd
            _ = _ := by rw [Nat.mul_assoc, ← pow_add]
        · exact Or.inr (hBounds z (Finset.mem_sdiff.mpr ⟨hzL, hzI⟩)).2
      · left
        have hUS : insert z A ⊆ S := Finset.insert_subset (Finset.mem_sdiff.mp hzS).1 hAS
        have hUCard : (insert z A).card = 10 := by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hzS).2, hACard]
        have hUL : Disjoint (insert z A) L := Finset.disjoint_left.mpr fun _ hpU hpL => by
          rcases Finset.mem_insert.mp hpU with rfl | hpA
          · exact hzL hpL
          · exact hFree _ hpA (Finset.mem_filter.mp hpL).2
        have hCards := (Finset.card_le_card (Finset.union_subset hUS hLS)).trans hSCard
        rw [Finset.card_union_of_disjoint hUL, hUCard] at hCards
        have hI3 : I.card ≤ 3 := by omega
        exact hIProd.symm.le.trans ((small_product hIS hI3).trans (by decide +kernel))
    exact near_two_binary_free_block_impossible negative hm hD hProd hz hs hBlock ha
      ⟨t, htFloor, hLinked⟩ hCases
  · have hFar (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hClose ⟨c, hc, hcD⟩
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 445 :=
      (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hFar hCount hG).2
    obtain ⟨hLarge, hWeight⟩ := early_binary_free_block_weight_le_173 negative hm hs hBlock ha
    have hUpper : 2 * (∏ p ∈ free b, p) * (∏ p ∈ S, p) * 11 ^ a ≤
        2 * 10 ^ 192 * 10 ^ 445 * 11 ^ 173 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) hProd)
        (Nat.pow_le_pow_right (by decide) hWeight)
    have hLower : 10 ^ 799 * exteriorFloor ≤ block m negative * t :=
      Nat.mul_le_mul hLarge.le htFloor
    exact (by decide +kernel : (2 : ℕ) * 10 ^ 192 * 10 ^ 445 * 11 ^ 173 ≤
      10 ^ 799 * exteriorFloor).not_gt ((hLower.trans_lt hLinked).trans_le hUpper)

#print axioms core45_two_binary_free_successor_impossible_at_twenty

end OMA.Erdos1052Z11TwoBinaryFreeSuccessorExclusionAtTwenty
