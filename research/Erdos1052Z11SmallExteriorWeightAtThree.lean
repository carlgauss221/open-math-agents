import Erdos1052Z11FarSixLargeSmallBinaryWeight

namespace OMA.Erdos1052Z11SmallExteriorWeightAtThree

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11PureHighBinarySuccessors (pureHighBinaryPrimes)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_high_binary_weight_mem)

private theorem top_excess_checks :
    ∀ V ∈ pureHighBinaryPrimes.powerset,
      (V.card ≤ 3 → (∑ p ∈ V, (padicValNat 2 (p + 1) - 126)) ≤ 27) ∧
      (V.card ≤ 2 → (∑ p ∈ V, (padicValNat 2 (p + 1) - 126)) ≤ 23) := by
  decide +kernel

/-- At most three small exteriors use only the three largest possible
excesses over weight 126. The pair bound uses only the largest two. -/
theorem core45_small_subset_binary_weight_le_of_card_le_three {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    U ⊆ S → U.card ≤ 3 →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 126 * U.card + 27 ∧
        (U.card ≤ 2 → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 126 * U.card + 23) := by
  intro P T S hUS hCard
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let V := U.filter (fun p => 126 < w p)
  have hVU : V ⊆ U := Finset.filter_subset _ _
  have hVCard := Finset.card_le_card hVU
  have hVHigh : V ⊆ pureHighBinaryPrimes := fun p hp =>
    core45_small_high_binary_weight_mem h hS hm4 he4 hb hCore
      (hUS (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
  obtain ⟨hTopThree, hTopTwo⟩ := top_excess_checks V (Finset.mem_powerset.mpr hVHigh)
  have hExcess : (∑ p ∈ U, (w p - 126)) = ∑ p ∈ V, (w p - 126) := by
    dsimp only [V]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : 126 < w p
    · rw [if_pos hp]
    · rw [if_neg hp, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hp)]
  have hSum : (∑ p ∈ U, w p) ≤ 126 * U.card + ∑ p ∈ V, (w p - 126) := calc
    _ ≤ ∑ p ∈ U, (126 + (w p - 126)) := Finset.sum_le_sum fun _ _ => by omega
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm 126 U.card, hExcess]
  exact ⟨hSum.trans (Nat.add_le_add_left (hTopThree (hVCard.trans hCard)) _),
    fun hTwo => hSum.trans (Nat.add_le_add_left (hTopTwo (hVCard.trans hTwo)) _)⟩

#print axioms core45_small_subset_binary_weight_le_of_card_le_three

end OMA.Erdos1052Z11SmallExteriorWeightAtThree
