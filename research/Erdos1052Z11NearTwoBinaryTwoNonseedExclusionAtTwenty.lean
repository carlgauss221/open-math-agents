import Erdos1052Z11NearNineBinaryFreePrefixWithTenth
import Erdos1052Z11NearTwoBinaryFreeBlockArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoBinaryTwoNonseedExclusionAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty
  (core45_two_binary_two_nonseed_two_cases_at_twenty)
open OMA.Erdos1052Z11TwoBinaryFreeBlockBudgetAtTwenty
  (core45_two_binary_free_block_budget_at_twenty)
open OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth
  (core45_near_nine_binary_free_prefix_with_tenth)
open OMA.Erdos1052Z11NearTwoBinaryFreeBlockArithmetic (near_two_binary_free_block_impossible)
open OMA.Erdos1052Z11SophieSourceBudget (block exteriorFloor core45_free_product_le)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 17000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1500

/-- Six large near exteriors cannot have two binary factors and two large
nonseeds. The position of the tenth small prime determines which bound
applies to the binary block with no large successor divisor. -/
theorem core45_near_two_binary_two_nonseed_impossible_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 → False := by
  intro P T G m e X B N hCount hG hB hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let L := S.filter (fun p => p ∣ X)
  have hm : m = 5314 ∨ m = 5318 :=
    core45_two_binary_two_nonseed_two_cases_at_twenty h hS hm4 he4 hb hCore hCount hG hB hN
  have hmCases : m = 5314 ∨ m = 5318 ∨ m = 7522 := hm.imp_right Or.inl
  obtain ⟨negative, q, s, a, hBlock, hIProd, hRest, ha, hBounds⟩ :=
    core45_two_binary_free_block_budget_at_twenty h hS hm4 he4 hb hCore hmCases hCount hG hB hN
  obtain ⟨hSCard, A, hAS, hACard, hFree, z, hzS, hz, hProd⟩ :=
    core45_near_nine_binary_free_prefix_with_tenth h hS hm4 he4 hb hCore hc hcD hm hCount hG
  change A ⊆ S at hAS
  change z ∈ S \ A at hzS
  change (∏ p ∈ S, p) ≤ z * 10 ^ 414 at hProd
  let I := L.filter (fun p => p ∣ s)
  change (∏ p ∈ I, p) = s at hIProd
  change (L \ I).Nonempty at hRest
  have hLS : L ⊆ S := Finset.filter_subset _ _
  have hIL : I ⊆ L := Finset.filter_subset _ _
  have hIS : I ⊆ S := hIL.trans hLS
  have hAL : Disjoint A L := Finset.disjoint_left.mpr fun x hpA hpL =>
    hFree x hpA (Finset.mem_filter.mp hpL).2
  have hLCard : L.card ≤ 5 := by
    have hCards := (Finset.card_le_card (Finset.union_subset hAS hLS)).trans hSCard
    rw [Finset.card_union_of_disjoint hAL, hACard] at hCards
    omega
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
  have hOther : ∃ t, exteriorFloor ≤ t ∧
      block m negative * t < 2 * (∏ p ∈ free b, p) * (∏ p ∈ S, p) * 11 ^ a := by
    obtain ⟨t, ht⟩ := hRest
    exact ⟨t, hBounds t ht⟩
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
        · exact Finset.disjoint_left.mp hAL hpA hpL
      have hCards := (Finset.card_le_card (Finset.union_subset hUS hLS)).trans hSCard
      rw [Finset.card_union_of_disjoint hUL, hUCard] at hCards
      have hI3 : I.card ≤ 3 := by omega
      exact hIProd.symm.le.trans ((small_product hIS hI3).trans (by decide +kernel))
  exact near_two_binary_free_block_impossible negative hm (core45_free_product_le b hb)
    hProd hz hs hBlock ha hOther hCases

#print axioms core45_near_two_binary_two_nonseed_impossible_at_twenty

end OMA.Erdos1052Z11NearTwoBinaryTwoNonseedExclusionAtTwenty
