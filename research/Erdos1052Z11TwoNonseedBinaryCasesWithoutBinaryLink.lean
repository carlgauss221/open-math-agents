import Erdos1052Z11SixLargeBinaryCap8050
import Erdos1052Z11TwoNonseedBudgetWithoutBinaryLink

namespace OMA.Erdos1052Z11TwoNonseedBinaryCasesWithoutBinaryLink

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed
  (core45_six_large_two_binary_has_large_nonseed_supplier)
open OMA.Erdos1052Z11TwoNonseedBudgetWithoutBinaryLink
  (core45_two_nonseed_power_le_without_binary_link)
open OMA.Erdos1052Z11SixLargeBinaryCap8050
  (core45_binary_le_8050_of_two_nonseed_budget_at_twenty core45_binary_cases_of_le_8050_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- Two large nonseeds without a binary supplier leave three large binary
factors and one large eleven factor. -/
theorem core45_three_binary_one_eleven_without_binary_link_at_twenty {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 2 →
      (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
      B.card = 3 ∧ E.card = 1 := by
  intro P T G m e B E N hCount hG hN hNoBinary
  have hSeedCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hSeedCases
  rcases hSeedCases with hCase | hCase | hCase | hCase
  · omega
  · exact ⟨hCase.1, hCase.2.1⟩
  · obtain ⟨hProd, hmUpper, _⟩ :=
      core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG
    obtain ⟨p, hp, q, hq, hDvd, _⟩ := core45_six_large_two_binary_has_large_nonseed_supplier
      h hS hm4 he4 hb hCore hCount hG hCase.1 hmUpper hProd
    exact (hNoBinary p hp q hq hDvd).elim
  · omega

/-- When neither of the two large nonseeds has a binary supplier, the
successor product forces one of three binary exponents. -/
theorem core45_two_large_nonseed_binary_cases_without_binary_link_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 2 →
      (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
      m ≤ 8050 ∧ (m = 5314 ∨ m = 5318 ∨ m = 7522) := by
  intro P T G m e B N hCount hG hN hNoBinary
  obtain ⟨hB, hE⟩ := core45_three_binary_one_eleven_without_binary_link_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN hNoBinary
  have hBudget := core45_two_nonseed_power_le_without_binary_link
    h hS hm4 he4 hb hCore hCount hG hE hN hNoBinary
  have hm := core45_binary_le_8050_of_two_nonseed_budget_at_twenty
    h hS hm4 he4 hb hCore hCount hG hB hBudget
  exact ⟨hm, core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore hCount hG hm⟩

#print axioms core45_three_binary_one_eleven_without_binary_link_at_twenty
#print axioms core45_two_large_nonseed_binary_cases_without_binary_link_at_twenty

end OMA.Erdos1052Z11TwoNonseedBinaryCasesWithoutBinaryLink
