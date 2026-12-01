import Erdos1052Z11TerminalWeightThrough4216At2458
import Erdos1052Z11ExceptionalSeedWeightsAt2458
import Erdos1052Z11ElevenSeedCofactorBudgetAt2458
import Erdos1052Z11SmallSeedPackingAt2458

namespace OMA.Erdos1052Z11ExcludeExceptionalTerminalAt2458

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TerminalWeightThrough4216At2458 (core45_single_nonseed_terminal_cases_at_2458)
open OMA.Erdos1052Z11SingleNonseedWeightCut2458AtTwenty
  (core45_single_nonseed_2458_weight_le_4216_at_twenty)
open OMA.Erdos1052Z11ExceptionalSeedWeightsAt2458 (exceptional_seed_weights_at_2458)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetAt2458 (core45_eleven_seed_cofactor_budget_at_2458)
open OMA.Erdos1052Z11SmallSeedPackingAt2458 (core45_small_seed_packing_at_2458)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- The eleven-valuation budget excludes the exceptional terminal successor
at exponent 2458. The remaining weight forces a single small seed divisor. -/
theorem core45_single_nonseed_weight_le_4185_at_2458 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2458) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      T.card = 20 ∧ S.card = 14 ∧ L.card = 1 ∧ J = ∅ ∧
      ∃ r, let w := padicValNat 2 (r + 1)
        N = {r} ∧ 4067 ≤ w ∧ w ≤ 4185 ∧ m = W + 384 + w ∧ W ≤ 863 ∧
          ((m = 5314 ∧ 745 ≤ W) ∨ (m = 5318 ∧ 749 ≤ W)) := by
  intro P T G S m e N W L J hCount hG hOne
  obtain ⟨r, hrN, hmEq, hCases⟩ :=
    core45_single_nonseed_terminal_cases_at_2458 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change m = W + 384 + w at hmEq
  change (w ≤ 4185 ∧ ((m = 5314 ∧ 745 ≤ W) ∨ (m = 5318 ∧ 749 ≤ W))) ∨
    (w = 4198 ∧ r + 1 = 2 ^ 4198 * 1331 ∧
      ((m = 5314 ∧ W = 732) ∨ (m = 5318 ∧ W = 736))) at hCases
  have hmCases : m = 5314 ∨ m = 5318 := by
    rcases hCases with ⟨_, hLow⟩ | ⟨_, _, hExceptional⟩
    · exact hLow.imp And.left And.left
    · exact hExceptional.imp And.left And.left
  have hWLo : 714 ≤ W := by
    rcases hCases with ⟨_, hLow⟩ | ⟨_, _, hExceptional⟩
    · rcases hLow with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
    · rcases hExceptional with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
  obtain ⟨_, _, hJS, hWHi, hMain⟩ :=
    core45_small_seed_packing_at_2458 h hS hm4 he4 hb hCore he hCount hG hmCases hWLo
  change J.card ≤ 1 at hJS
  change W ≤ 863 at hWHi
  change 735 ≤ W → T.card = 20 ∧ S.card = 14 ∧ L.card = 1 ∧ J = ∅ at hMain
  have hLow : w ≤ 4185 ∧ ((m = 5314 ∧ 745 ≤ W) ∨ (m = 5318 ∧ 749 ≤ W)) := by
    rcases hCases with hLow | ⟨_, hrShape, _⟩
    · exact hLow
    obtain ⟨r₀, hr₀N, _, y, hyG, d, hOrder, hLink, hProduct, _⟩ :=
      core45_single_nonseed_2458_weight_le_4216_at_twenty h hS hm4 he4 hb hCore he hCount hOne
    change N = {r₀} at hr₀N
    have hrEq := Finset.singleton_inj.mp (hr₀N.symm.trans hrN)
    subst r₀
    obtain ⟨z, _, hzProduct, hBudget⟩ :=
      core45_eleven_seed_cofactor_budget_at_2458 (r := r) (y := y) (d := d)
        h hS hm4 he4 hb hCore he hCount hG hOne (show m ≤ 5318 by omega) hrN hyG hProduct
    let s := ∏ p ∈ J, p
    change d = z * s at hzProduct
    have hs : s ≤ 10 ^ 90 := calc
      s ≤ (∏ _p ∈ J, (10 : ℕ) ^ 45) := Finset.prod_le_prod' fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      _ = (10 ^ 45) ^ J.card := by simp
      _ ≤ (10 ^ 45) ^ 1 := Nat.pow_le_pow_right (by decide) hJS
      _ ≤ 10 ^ 90 := by decide +kernel
    obtain ⟨hr11, hy11, hz11⟩ :=
      exceptional_seed_weights_at_2458 hrShape hOrder hLink hProduct hzProduct.symm hs
    have hSCard : S.card ≤ 14 := by
      have hPartition : S.card + G.card = T.card := by
        simpa only [S, G, not_le] using
          Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
      omega
    have hp11 (p : ℕ) (hp : p ∈ S) : padicValNat 11 (p + 1) ≤ 43 := by
      by_contra! hHigh
      have hDiv : (11 : ℕ) ^ 44 ∣ p + 1 :=
        (pow_dvd_pow 11 hHigh).trans pow_padicValNat_dvd
      have hSize := (Nat.le_of_dvd (Nat.succ_pos p) hDiv).trans
        (Nat.succ_le_succ (Finset.mem_filter.mp hp).2)
      exact (by decide +kernel : (10 : ℕ) ^ 45 + 1 < 11 ^ 44).not_ge hSize
    let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
    have hW11 : W11 ≤ 602 := calc
      W11 ≤ ∑ _p ∈ S, (43 : ℕ) := Finset.sum_le_sum hp11
      _ = S.card * 43 := by simp
      _ ≤ 602 := Nat.mul_le_mul_right 43 hSCard
    change e ≤ 1618 + W11 + padicValNat 11 (r + 1) +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
    change e = 2458 at he
    omega
  obtain ⟨hwHi, hmW⟩ := hLow
  obtain ⟨hT, hSCard, hL, hJ⟩ := hMain (by rcases hmW with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega)
  exact ⟨hT, hSCard, hL, hJ, r, hrN, by omega, hwHi, hmEq, hWHi, hmW⟩

#print axioms core45_single_nonseed_weight_le_4185_at_2458

end OMA.Erdos1052Z11ExcludeExceptionalTerminalAt2458
