import Erdos1052Z11FarCloseTwoSmallSeedsAt2362
import Erdos1052Z11Core45SixLargeSeedCases

namespace OMA.Erdos1052Z11FarBinarySupportAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarCloseTwoSmallSeedsAt2362 (core45_far_single_small_binary_seed_at_2362)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)

set_option maxRecDepth 16000

/-- The normalized binary seed has four exterior prime divisors.
Exactly one is at or below the small-prime cutoff. -/
theorem core45_far_binary_support_counts_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (T.filter (fun p => p ∣ X)).card = 4 ∧ (S.filter (fun p => p ∣ X)).card = 1 := by
  intro P T G S m e N X hCount hG hN
  have hSmall : (S.filter (fun p => p ∣ X)).card = 1 :=
    (core45_far_single_small_binary_seed_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hN).2.1
  have hLarge : (G.filter (fun p => p ∣ X)).card = 3 := by
    rcases core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG with
      ⟨hB, _, _⟩ | ⟨_, _, hTwo⟩ | ⟨_, _, hTwo⟩ | ⟨_, _, hThree⟩
    · exact hB
    · change N.card = 2 at hTwo
      omega
    · change N.card = 2 at hTwo
      omega
    · change N.card = 3 at hThree
      omega
  have hSplit := Finset.card_filter_add_card_filter_not
    (s := T.filter (fun p => p ∣ X)) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSFilter : (T.filter (fun p => p ∣ X)).filter (fun p => p ≤ 10 ^ 45) =
      S.filter (fun p => p ∣ X) := by
    ext p
    simp only [S, Finset.mem_filter]
    tauto
  have hGFilter : (T.filter (fun p => p ∣ X)).filter (fun p => ¬ p ≤ 10 ^ 45) =
      G.filter (fun p => p ∣ X) := by
    ext p
    simp only [G, Finset.mem_filter, not_le]
    tauto
  rw [hSFilter, hGFilter, hSmall, hLarge] at hSplit
  exact ⟨hSplit.symm, hSmall⟩

#print axioms core45_far_binary_support_counts_at_2362

end OMA.Erdos1052Z11FarBinarySupportAt2362
