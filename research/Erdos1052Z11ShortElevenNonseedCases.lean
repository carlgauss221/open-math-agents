import Erdos1052Z11FarNinePrefixBudgetAtEighteen
import Erdos1052Z11NearLowElevenShortPrefix
import Erdos1052Z11ThreeLargeNonseedsAtEighteen

namespace OMA.Erdos1052Z11ShortElevenNonseedCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNinePrefixBudgetAtEighteen (core45_far_nine_prefix_budget_for_eighteen)
open OMA.Erdos1052Z11NearLowElevenShortPrefix (core45_near_six_short_nondivisors_of_low_eleven)
open OMA.Erdos1052Z11ThreeLargeNonseedsAtEighteen
  (core45_short_eleven_three_large_nonseeds core45_short_eleven_three_large_nonseeds_of_budget)

/-- Both profiles at the short eleven exponents contain three large exterior
primes that divide neither seed. -/
theorem core45_three_large_nonseeds_short_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → ∃ N ⊆ T, N.card = 3 ∧ ∀ p ∈ N,
      10 ^ 45 < p ∧ (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 18 → _
  intro hCount
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨U, hU, hUCard, hUSmall, hUSum, _⟩ :=
      core45_near_six_short_nondivisors_of_low_eleven h hS hm4 he4 hb hCore hc hcD heShort
    obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_short_eleven_three_large_nonseeds
      h hS hm4 he4 hb hCore heShort hCount hU hUCard hUSmall hUSum
    refine ⟨N, hN, hNCard, fun p hp => ?_⟩
    obtain ⟨hpBig, hpB, hpE⟩ := hNInfo p hp
    exact ⟨(by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hpBig, hpB, hpE⟩
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hU, hUCard, hUSmall, hUSum⟩ :=
      core45_far_nine_prefix_budget_for_eighteen h hS hm4 he4 hb hCore hAbsent
    have hTail : (T \ U).card ≤ 9 := by
      rw [Finset.card_sdiff_of_subset hU, hUCard]
      exact Nat.sub_le_sub_right hCount 9
    obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_short_eleven_three_large_nonseeds_of_budget
      (B := 5 * 10 ^ 45) (L := 151) (K := 9) (A := 873) h hS hm4 he4 hb hCore heShort
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
      hU hTail hUSmall hUSum
    refine ⟨N, hN, hNCard, fun p hp => ?_⟩
    obtain ⟨hpBig, hpB, hpE⟩ := hNInfo p hp
    exact ⟨(by decide : (10 : ℕ) ^ 45 ≤ 5 * 10 ^ 45).trans_lt hpBig, hpB, hpE⟩

#print axioms core45_three_large_nonseeds_short_eleven

end OMA.Erdos1052Z11ShortElevenNonseedCases
