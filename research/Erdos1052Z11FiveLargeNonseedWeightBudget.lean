import Erdos1052Z11SmallSuccessorWeightBudget
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11NearSevenSmallExteriorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeNonseedWeightBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (core45_five_large_support_distribution)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11SmallSuccessorWeightBudget
  (far_small_successor_weight_le near_small_successor_weight_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

private theorem core45_nonseed_weight_budget_of_small {n b smallBudget : ℕ}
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
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
      (S.card ≤ 13 → (∀ p ∈ S, 0 < p) → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallBudget) →
      m ≤ (383 + smallBudget) + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let F := G \ N
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 5 →
    (S.card ≤ 13 → (∀ p ∈ S, 0 < p) → (∑ p ∈ S, w p) ≤ smallBudget) →
    m ≤ (383 + smallBudget) + ∑ p ∈ N, w p
  intro hCount hGCount hSmall
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGCard : G.card = 5 := le_antisymm hGCount
    (core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount)
  have hSEq : S = T \ G := by
    simpa only [S, G, not_lt] using
      (Finset.filter_not (p := fun p : ℕ => (10 : ℕ) ^ 45 < p) T)
  have hSCard : S.card ≤ 13 := by
    have hPartition : S.card + G.card = T.card := by
      rw [hSEq]
      exact Finset.card_sdiff_add_card_eq_card hGT
    omega
  have hSSum : (∑ p ∈ S, w p) ≤ smallBudget :=
    hSmall hSCard (fun p hp => (hP p
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1).1.pos)
  have hNPos : 1 ≤ N.card := by
    rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hGCount with
      ⟨_, _, hCard⟩ | ⟨_, _, hCard⟩ | ⟨_, _, hCard⟩ <;>
      change N.card = _ at hCard <;> omega
  have hFCard : F.card ≤ 4 := by
    have hPartition : F.card + N.card = G.card := Finset.card_sdiff_add_card_eq_card hNG
    omega
  have hFWeight (p : ℕ) (hp : p ∈ F) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp (hGT hpG)).1
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
    rcases hSeed with hpBinary | hpEleven
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpEleven)
  have hFSum : (∑ p ∈ F, w p) ≤ 4 := calc
    _ = ∑ _p ∈ F, 1 := Finset.sum_congr rfl hFWeight
    _ = F.card := by simp
    _ ≤ _ := hFCard
  have hTotal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  rw [← Finset.sum_sdiff (f := w) hGT, ← Finset.sum_sdiff (f := w) hNG, ← hSEq] at hTotal
  change m = (∑ p ∈ S, w p) + ((∑ p ∈ F, w p) + (∑ p ∈ N, w p)) + 379 at hTotal
  omega

/-- The small product in a far profile leaves this binary weight for
the large primes outside the two seed supports. -/
theorem core45_far_large_nonseed_weight_budget {n b : ℕ}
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
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
      m ≤ 1794 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  dsimp only
  intro hCount hGCount
  refine core45_nonseed_weight_budget_of_small (smallBudget := 1411)
    h hS hm4 he4 hb hCore hCount hGCount ?_
  intro hCard hPos
  obtain ⟨_, _, _, _, hProd⟩ := core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  exact far_small_successor_weight_le hCard hPos hProd

/-- The close-profile product gives the corresponding residual binary weight. -/
theorem core45_near_large_nonseed_weight_budget {n b c : ℕ}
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
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
      m ≤ 1864 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  dsimp only
  intro hCount hGCount
  refine core45_nonseed_weight_budget_of_small (smallBudget := 1481)
    h hS hm4 he4 hb hCore hCount hGCount ?_
  intro hCard hPos
  have hProd := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
  exact near_small_successor_weight_le hCard hPos hProd

#print axioms core45_far_large_nonseed_weight_budget
#print axioms core45_near_large_nonseed_weight_budget

end OMA.Erdos1052Z11FiveLargeNonseedWeightBudget
