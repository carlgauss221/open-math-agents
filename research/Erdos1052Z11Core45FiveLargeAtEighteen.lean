import Erdos1052Z11FarNinePrefixBudgetAtEighteen
import Erdos1052Z11ThreeLargeNonseedsAtEighteen
import Erdos1052Z11NearShortElevenSixLarge
import Erdos1052Z11FourLargeHighElevenExclusion
import Erdos1052Z11EighteenFiveGroupedTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNinePrefixBudgetAtEighteen (core45_far_nine_prefix_budget_for_eighteen)
open OMA.Erdos1052Z11ThreeLargeNonseedsAtEighteen (core45_short_eleven_three_large_nonseeds_of_budget)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11NearShortElevenSixLarge (core45_near_six_large_short_eleven)
open OMA.Erdos1052Z11FourLargeHighElevenExclusion (core45_five_large_high_eleven)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (least_prime_cases)
open OMA.Erdos1052Z11EighteenFiveGroupedTail (eighteen_five_grouped_tail_cap near_eighteen_five_grouped_tail_cap)
open private W from Erdos1052Z11Without240283

/-- The far profiles at the short eleven exponents have at least five exterior
primes above `5 * 10^45`. -/
theorem core45_far_five_large_short_eleven {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → ∃ H ⊆ T, H.card = 5 ∧ ∀ p ∈ H, 5 * 10 ^ 45 < p := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 18 → _
  intro hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUSum⟩ :=
    core45_far_nine_prefix_budget_for_eighteen h hS hm4 he4 hb hCore hAbsent
  have hVCard : (T \ U).card ≤ 9 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    change T.card - 9 ≤ 9
    exact Nat.sub_le_sub_right hCount 9
  obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_short_eleven_three_large_nonseeds_of_budget
    (B := 5 * 10 ^ 45) (L := 151) (K := 9) (A := 873) h hS hm4 he4 hb hCore heShort
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hU hVCard hUSmall hUSum
  obtain ⟨_, _, u, hu, v, hv, y, _, hDistinct, _, _, _, huSeed, hvSeed, _, huBig, hvBig, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have huv : u ≠ v := by
    intro heq
    subst v
    simp at hDistinct
  have huN : u ∉ N := fun huN => (hNInfo u huN).2.1 huSeed
  have hvN : v ∉ N := fun hvN => (hNInfo v hvN).2.1 hvSeed
  have huV : u ∉ insert v N := fun huV => (Finset.mem_insert.mp huV).elim huv huN
  refine ⟨insert u (insert v N), Finset.insert_subset hu (Finset.insert_subset hv hN), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem huV, Finset.card_insert_of_notMem hvN, hNCard]
  · intro p hp
    have hCut : (5 : ℕ) * 10 ^ 45 ≤ 10 ^ 47 := by decide
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hCut.trans_lt huBig
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hCut.trans_lt hvBig
    · exact (hNInfo p hp).1

/-- Every eighteen-exterior profile of either 45-prime core has at least five
simple exterior primes above `10^45`. -/
theorem core45_five_large_at_eighteen {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 5 ≤ (T.filter fun p => 10 ^ 45 < p).card := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 18 → 5 ≤ (T.filter fun p => 10 ^ 45 < p).card
  intro hCount
  by_cases heLarge : 838 ≤ n.factorization 11
  · exact core45_five_large_high_eleven h hS hm4 he4 hb hCore heLarge hCount
  obtain ⟨_, _, heCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  have heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386 := by omega
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨H, hH, hCard, hBig⟩ := core45_near_six_large_short_eleven
      h hS hm4 he4 hb hCore hc hcD heShort hCount
    have hSubset : H ⊆ T.filter (fun p => 10 ^ 45 < p) := fun p hp => Finset.mem_filter.mpr
      ⟨hH hp, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hBig p hp)⟩
    exact (by omega : 5 ≤ H.card).trans (Finset.card_le_card hSubset)
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨H, hH, hCard, hBig⟩ :=
      core45_far_five_large_short_eleven h hS hm4 he4 hb hCore hAbsent heShort hCount
    rw [← hCard]
    exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr
      ⟨hH hp, (by decide : (10 : ℕ) ^ 45 ≤ 5 * 10 ^ 45).trans_lt (hBig p hp)⟩

/-- The five large exteriors group into one weight at floors through `10^44`. -/
theorem core45_eighteen_five_tail_cap {n b j L : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → U ⊆ T → U.card = j → (∀ p ∈ U, p ≤ 10 ^ 45) →
    0 < L → L ≤ 10 ^ 44 → (∀ p ∈ T \ U, L ≤ p) →
    (∏ p ∈ T \ U, W p) ≤ W L ^ (14 - j) := by
  dsimp only
  intro hCount
  exact eighteen_five_grouped_tail_cap hCount
    (core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount)

/-- After a close prime and `j` further short exteriors, thirteen minus `j`
weights bound the tail. -/
theorem core45_near_eighteen_five_tail_cap {n b c j L : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 18 → D ⊆ A → A ⊆ P → A.card = D.card + j →
    (∀ p ∈ A \ D, p ≤ 10 ^ 45) → 0 < L → L ≤ 10 ^ 44 →
    (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (13 - j) := by
  dsimp only
  intro hCount
  obtain ⟨p, hp, _, _, hClose⟩ := least_prime_cases h hS hm4 he4 hb hCore
  have hcT := hClose c hc hcD ▸ hp
  have hcSmall := (by decide +kernel : ∀ q ∈ closePrimes, q ≤ 10 ^ 45) c hc
  exact near_eighteen_five_grouped_tail_cap hCount
    (core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount) hcT hcSmall

#print axioms core45_far_five_large_short_eleven
#print axioms core45_five_large_at_eighteen
#print axioms core45_eighteen_five_tail_cap
#print axioms core45_near_eighteen_five_tail_cap

end OMA.Erdos1052Z11Core45FiveLargeAtEighteen
