import Erdos1052Z11ThreeNonseedBudgetWithoutBinaryLink
import Erdos1052Z11TwoBinaryBlockSuccessorWeights
import Erdos1052Z11SixLargeBinaryCap8050
import Erdos1052Z11SmallBinarySupportAtThreeExponents
import Erdos1052Z11ThreeSophieExponents

namespace OMA.Erdos1052Z11ThreeNonseedsRequireBinaryLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeSophie486 (six_large_sophie486_checks)
open OMA.Erdos1052Z11SixLargeBinaryCap8050 (core45_binary_cases_of_le_8050_at_twenty)
open OMA.Erdos1052Z11SophieSourceBudget
  (block normalized_blocks_at_three_exponents core45_small_binary_support_le_five_at_twenty)
open OMA.Erdos1052Z11TwoBinaryBlockSuccessorWeights
  (two_binary_block_weights_lt early_binary_block_217_residues)
open OMA.Erdos1052Z11ThreeNonseedBudgetWithoutBinaryLink
  (core45_three_nonseed_power_le_without_binary_link)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 16000

/-- Three large primes outside both seeds require a binary supplier.
If all three reach the eleven seed, its exponent cancels in a product
bound and the binary block residues exclude the remaining exponents. -/
theorem core45_three_large_nonseeds_have_binary_link_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 3 → ∃ p ∈ B, ∃ r ∈ N, r ∣ p + 1 := by
  intro P T G m e B N hCount hG hN
  by_contra! hNo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let L := S.filter (fun p => p ∣ X)
  let v (p : ℕ) := padicValNat 11 (p + 1)
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hB : B.card = 2 := by omega
  obtain ⟨p, q, hpq, hBPair⟩ := Finset.card_eq_two.mp hB
  have hST : S ∪ G = T := by
    ext r
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hPrime (r : ℕ) (hr : r ∈ T) : r.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hr).1))
  have hSProd : (∏ r ∈ S, r) ≤ 10 ^ 503 :=
    (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hX : X ∣ ∏ r ∈ T, r := (dvd_mul_right _ _).trans
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hL : (∏ r ∈ L, r) ≤ 10 ^ 503 := by
    apply le_trans _ hSProd
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun r hr _ => (hPrime r ((Finset.filter_subset _ _) hr)).pos)
  have hBudget := core45_three_nonseed_power_le_without_binary_link
    h hS hm4 he4 hb hCore hCount hG hN hNo
  change (2 : ℕ) ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + ∑ r ∈ B, v r) at hBudget
  have hmTight : m ≤ 5698 := by
    let s := m / 2
    obtain ⟨hProduct, hA, hD⟩ := six_large_sophie486_checks
      (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
    change (2 ^ (2 * s) + 1) / 5 = upperBinarySophieA s * upperBinarySophieB s at hProduct
    have hmMod : m % 4 = 2 := hm4
    rw [show 2 * s = m by dsimp only [s]; omega] at hProduct
    change X = upperBinarySophieA s * upperBinarySophieB s at hProduct
    have hFloor := hSProd.trans (by decide +kernel : (10 : ℕ) ^ 503 ≤ 10 ^ 630)
    have hWeight : (∑ r ∈ B, v r) ≤ 970 := by
      rw [hProduct] at hX
      have hEq : G.filter (fun r => r ∣ upperBinarySophieA s * upperBinarySophieB s) = {p, q} := by
        rw [← hProduct]
        exact hBPair
      have hBound := two_binary_block_weights_lt hPrime hST (hFloor.trans_lt hA.1)
        (hFloor.trans_lt hD.1) hX hEq hpq (by rwa [← hProduct])
        hA.2.2 hD.2.2
      rwa [← hProduct] at hBound
    by_contra! hm
    have hCap : (2 : ℕ) ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ 1050 :=
      hBudget.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    have hLo : (2 : ℕ) ^ 5320 ≤ 2 ^ (m - 382) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide +kernel : (2 ^ 14 * 10 ^ 503) * 11 ^ 1050 < (2 : ℕ) ^ 5320).not_ge
      (hLo.trans hCap)
  have hmCases := core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore
    hCount hG (hmTight.trans (by decide))
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hmCases
  have hmEarly : m = 5314 ∨ m = 5318 := by omega
  have hLCard : L.card ≤ 5 :=
    core45_small_binary_support_le_five_at_twenty h hS hm4 he4 hb hCore hmCases hCount hG
  have hLTight : (∏ r ∈ L, r) ≤ 10 ^ 225 := calc
    _ ≤ ∏ _r ∈ L, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun r hr =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    _ = 10 ^ (45 * L.card) := by rw [Finset.prod_const, ← pow_mul]
    _ ≤ 10 ^ 225 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hBlocks, hA, hD, _, _⟩ := normalized_blocks_at_three_exponents hmCases
  change block m false * block m true = X at hBlocks
  have hFloor := hSProd.trans (by decide +kernel : (10 : ℕ) ^ 503 ≤ 10 ^ 799)
  have hPair : G.filter (fun r => r ∣ block m false * block m true) = {p, q} := by
    rw [hBlocks]
    exact hBPair
  have hWeight : (∑ r ∈ B, v r) ≤ 432 := by
    have hBound := two_binary_block_weights_lt hPrime hST (hFloor.trans_lt hA)
      (hFloor.trans_lt hD) (hBlocks.symm ▸ hX) hPair hpq (by rwa [hBlocks])
      (early_binary_block_217_residues hmEarly false) (early_binary_block_217_residues hmEarly true)
    rwa [hBlocks] at hBound
  have hCap : (2 : ℕ) ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ 512 :=
    hBudget.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hLo : (2 : ℕ) ^ 4932 ≤ 2 ^ (m - 382) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide +kernel : (2 ^ 14 * 10 ^ 503) * 11 ^ 512 < (2 : ℕ) ^ 4932).not_ge
    (hLo.trans hCap)

#print axioms core45_three_large_nonseeds_have_binary_link_at_twenty

end OMA.Erdos1052Z11ThreeNonseedsRequireBinaryLink
