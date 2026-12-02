import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11FarExcludeEightLargeOfChecks
import Erdos1052Z11FarTenthWeightWindow
import Erdos1052Z11FarEightTightRowsB34
import Erdos1052Z11FarTenSmallOfSevenLarge
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExcludeTenLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_at_most_ten_large_at_twenty)
open OMA.Erdos1052Z11FarExcludeEightLargeOfChecks (core45_far_contradiction_of_checked_tenth_window)
open OMA.Erdos1052Z11FarTenthWeightWindow (core45_far_tenth_weight_window_of_cutoffs)
open OMA.Erdos1052Z11FarEightTightRowsB34 (checked_far_eight_tight_head_b34)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_prefix_of_large_budget)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

/-- The ten large factors together fit inside the tail of the verified
tenth-prime window, so the checked rows exclude this profile. -/
theorem core45_far_exclude_ten_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 10 → False := by
  intro P T G hCount hTen
  let C := coreWith2179742219647188991 b
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hAll : T.card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
  have hTight (D : Finset ℕ) (j L : ℕ) (hj : j ≤ 9) (hDP : D ⊆ P)
      (hDCard : D.card = C.card + j) (hShort : ∀ p ∈ D \ C, p < 10 ^ 39)
      (hL : 0 < L) (hLHi : L ≤ 10 ^ 30) (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (11 - j) := by
    have hGAfter : G ⊆ P \ D := by
      intro p hp
      obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hpT
      refine Finset.mem_sdiff.mpr ⟨hpP, fun hpD => ?_⟩
      exact (hShort p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge
        ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45).trans hpBig.le)
    have hBudget : (P \ D).card + 1 ≤ (11 - j) + G.card := by
      have hSplit := Finset.card_sdiff_add_card_eq_card hDP
      omega
    have hGrouped : W (10 ^ 45) ^ G.card ≤ W L := by
      rw [hTen]
      exact (by decide +kernel : W (10 ^ 45) ^ 10 ≤ W (10 ^ 30)).trans
        (weight_antitone_of_pos hL hLHi)
    exact abundance_tail_le_pow_of_grouped_weights hGAfter hBudget
      (fun _ hp => (Finset.mem_filter.mp hp).2.le) (by decide) hL hFloor hGrouped
  have hV : ∃ V ⊆ T, V.card = 10 ∧ ∀ p ∈ V, p < 52 * 10 ^ 28 := by
    obtain ⟨_, V, hVT, hVCard, hVSmall, _⟩ :=
      core45_far_ten_small_prefix_of_large_budget (k := 9) h hS hm4 he4 hb hCore hAbsent
        (show T.card + 1 ≤ 12 + 9 by omega) (by decide) (by decide)
        (show 9 ≤ G.card by omega)
    exact ⟨V, hVT, hVCard, hVSmall⟩
  refine core45_far_contradiction_of_checked_tenth_window h hS hm4 he4 hb hCore hAbsent
    (checked_far_eight_tight_head_b34 hb) ?_ ?_ ?_
  · intro D j L hj hDP hDCard hShort hL hLHi hFloor
    exact (hTight D j L hj hDP hDCard hShort hL hLHi hFloor).trans
      (pow_le_pow_right₀ (weight_one _) (Nat.sub_le_sub_right (by decide : 11 ≤ 12) j))
  · intro D j L hj hDP hDCard hShort hL hLHi hFloor
    exact hTight D j L hj hDP hDCard
      (fun p hp => (hShort p hp).trans_lt (by decide)) hL hLHi hFloor
  · intro U hUT hUCard hUSmall D
    obtain ⟨x, hx, hxMin, hxCap, _, hRaw, hUpper⟩ :=
      core45_far_tenth_weight_window_of_cutoffs (B₀ := 10 ^ 45) (B₁ := 10 ^ 34) (k := 10)
        h hS hm4 he4 hb hCore (by decide) (by decide +kernel) hCount hTen hV
        U hUT hUCard (fun p hp => (hUSmall p hp).trans (by decide))
    exact ⟨x, hx, hxMin, hxCap, hRaw, hUpper⟩

/-- The far profile at twenty has at most nine exteriors above (10^{45}). -/
theorem core45_far_at_most_nine_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card ≤ 9 := by
  intro P T G hCount
  have hUpper : G.card ≤ 10 := core45_at_most_ten_large_at_twenty h hS hm4 he4 hb hCore hCount
  by_contra hTooMany
  exact core45_far_exclude_ten_large_at_twenty h hS hm4 he4 hb hCore hAbsent hCount
    (show G.card = 10 by omega)

#print axioms core45_far_exclude_ten_large_at_twenty
#print axioms core45_far_at_most_nine_large_at_twenty

end OMA.Erdos1052Z11FarExcludeTenLargeAtTwenty
