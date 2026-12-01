import Erdos1052Z11Core45FiveLargeAtTwentySeedCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeSeedWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- Each small eleven factor has binary successor weight one. This saves
149 from the bound for each such factor among the small exteriors. -/
theorem core45_twenty_seed_weight_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → U.card ≤ 20 - G.card ∧
      m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
        ∑ p ∈ N, padicValNat 2 (p + 1) := by
  intro P T S G m e N U hCount
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hSCard : S.card ≤ 20 - G.card := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hUCard := (Finset.card_le_card hUS).trans hSCard
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hUSum : (∑ p ∈ U, w p) = U.card := calc
    _ = ∑ _p ∈ U, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP (hST (hUS hp)))
      have hpRaw := (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd h122)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpRaw)
    _ = _ := by simp
  have hUSdiff : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hUS
  have hOtherSum : (∑ p ∈ S \ U, w p) ≤ 150 * (20 - G.card - U.card) := calc
    _ ≤ ∑ _p ∈ S \ U, (150 : ℕ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hSmall := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      exact binary_weight_le_of_bound (Nat.lt_succ_of_le hSmall) (by decide +kernel)
    _ = (S \ U).card * 150 := by simp
    _ ≤ _ := by
      rw [hUSdiff, Nat.mul_comm (S.card - U.card) 150]
      exact Nat.mul_le_mul_left 150 (Nat.sub_le_sub_right hSCard _)
  have hSmall := Finset.sum_sdiff (f := w) hUS
  have hSplit : T \ S = G := by
    ext p
    simp only [G, S, Finset.mem_sdiff, Finset.mem_filter, ← not_le]
    tauto
  have hGSum : (∑ p ∈ G \ N, w p) = G.card - N.card := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP (hGT hpG))
      by_cases hpBinary : p ∣ 2 ^ m + 1
      · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
      have hpEleven : p ∣ 1 + 11 ^ e := by
        by_contra hpNoEleven
        exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hpBinary, hpNoEleven⟩)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpEleven)
    _ = _ := by simp [Finset.card_sdiff_of_subset hNG]
  rw [← Finset.sum_sdiff hST, hSplit, ← Finset.sum_sdiff hNG, hGSum] at hVal
  change U.card ≤ 20 - G.card ∧ m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) + ∑ p ∈ N, w p
  exact ⟨hUCard, by omega⟩

theorem core45_five_large_seed_weight_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 5 → U.card ≤ 15 ∧
      m ≤ 379 + (5 - N.card) + (U.card + 150 * (15 - U.card)) +
        ∑ p ∈ N, padicValNat 2 (p + 1) := by
  intro P T S G m e N U hCount hG
  have hW := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card ∧
    m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
      ∑ p ∈ N, padicValNat 2 (p + 1) at hW
  simpa only [hG] using hW

#print axioms core45_twenty_seed_weight_budget
#print axioms core45_five_large_seed_weight_budget

end OMA.Erdos1052Z11Core45FiveLargeSeedWeight
