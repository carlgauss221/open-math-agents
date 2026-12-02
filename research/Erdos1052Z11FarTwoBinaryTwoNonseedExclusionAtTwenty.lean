import Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty
import Erdos1052Z11TwoBinaryFreeBlockBudgetAtTwenty
import Erdos1052Z11SophieSourceBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty
  (core45_two_binary_two_nonseed_two_cases_at_twenty)
open OMA.Erdos1052Z11TwoBinaryFreeBlockBudgetAtTwenty
  (core45_two_binary_free_block_budget_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11SophieSourceBudget
  (block exteriorFloor core45_small_binary_support_le_five_at_twenty core45_free_product_le)
open private free from Erdos1052Z11Core45FarSieveData
open private blockChecks block_checks small_block_weight from Erdos1052Z11SophieSourceBudget

set_option maxRecDepth 17000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1500

/-- The existing residue row for four small factors bounds the eleven power
of the sole large factor in an early normalized binary block. -/
theorem early_binary_free_block_weight_le_173 {m q s a : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hs : s ≤ 10 ^ 180)
    (hBlock : block m negative = q * s) (ha : 11 ^ a ∣ q + 1) :
    10 ^ 799 < block m negative ∧ a ≤ 173 := by
  have hRows := block_checks hm negative
  simp only [blockChecks, Bool.and_eq_true] at hRows
  obtain ⟨⟨hSize, hSmallRows⟩, _⟩ := hRows
  have hSmall := of_decide_eq_true
    (List.all_eq_true.mp hSmallRows 4 (by decide : 4 ∈ List.range' 1 5))
  have hWeight := small_block_weight hBlock ha hSmall.1 ((Nat.add_le_add_left hs _).trans_lt hSmall.2)
  change a < 174 at hWeight
  exact ⟨(of_decide_eq_true hSize).1, by omega⟩

/-- Six large far exteriors cannot have two binary factors and two large
nonseeds. Both cores have the same contradiction from the free successor
and the small factor in the other binary block. -/
theorem core45_far_two_binary_two_nonseed_impossible_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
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
  have hL : L.card ≤ 5 :=
    core45_small_binary_support_le_five_at_twenty h hS hm4 he4 hb hCore hmCases hCount hG
  obtain ⟨negative, q, s, a, hBlock, hIProd, hRest, ha, hBounds⟩ :=
    core45_two_binary_free_block_budget_at_twenty h hS hm4 he4 hb hCore hmCases hCount hG hB hN
  let I := L.filter (fun p => p ∣ s)
  change (∏ p ∈ I, p) = s at hIProd
  change (L \ I).Nonempty at hRest
  have hICard : I.card ≤ 4 := by
    have hPartition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : I ⊆ L)
    change (L \ I).card + I.card = L.card at hPartition
    have hOutside := Finset.card_pos.mpr hRest
    omega
  have hs : s ≤ 10 ^ 180 := calc
    _ = ∏ p ∈ I, p := hIProd.symm
    _ ≤ ∏ _p ∈ I, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _p hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).2
    _ = 10 ^ (45 * I.card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ 10 ^ 180 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hBlockLarge, hWeight⟩ := early_binary_free_block_weight_le_173 negative hm hs hBlock ha
  obtain ⟨t, ht⟩ := hRest
  obtain ⟨htFloor, hLinked⟩ := hBounds t ht
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 445 :=
    (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hUpper : 2 * (∏ p ∈ free b, p) * (∏ p ∈ S, p) * 11 ^ a ≤ 2 * 10 ^ 637 * 11 ^ 173 := calc
    _ ≤ 2 * (10 : ℕ) ^ 192 * 10 ^ 445 * 11 ^ 173 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (core45_free_product_le b hb)) hProd)
        (Nat.pow_le_pow_right (by decide) hWeight)
    _ = _ := by
      rw [show (10 : ℕ) ^ 637 = 10 ^ 192 * 10 ^ 445 by exact pow_add (10 : ℕ) 192 445]
      ac_rfl
  have hLower : (10 : ℕ) ^ 799 * exteriorFloor ≤ block m negative * t :=
    Nat.mul_le_mul hBlockLarge.le htFloor
  exact (by decide +kernel : (2 : ℕ) * 10 ^ 637 * 11 ^ 173 ≤ 10 ^ 799 * exteriorFloor).not_gt
    ((hLower.trans_lt hLinked).trans_le hUpper)

#print axioms early_binary_free_block_weight_le_173
#print axioms core45_far_two_binary_two_nonseed_impossible_at_twenty

end OMA.Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty
