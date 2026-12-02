import Erdos1052Z11FarFourteenCompositeTenthBound
import Erdos1052Z11FarNineSmallExteriors
import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTenSmallOfSevenLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_tenth_bound_of_short_tail_cap)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_nine_small_prefix)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

/-- Up to nine large exterior weights replace one small-tail factor,
leaving the same short traversal for the first ten small exteriors. -/
theorem core45_far_ten_small_prefix_of_large_budget {n b k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card + 1 ≤ 12 + k → 1 ≤ k → k ≤ 9 → k ≤ G.card → G.card ≤ k + 1 ∧
      ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806 := by
  intro P C T G hCount hKLo hKHi hG
  obtain ⟨_, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCoreP
  obtain ⟨H, hHG, hHCard⟩ := Finset.exists_subset_card_eq hG
  have hHT : H ⊆ T := hHG.trans (Finset.filter_subset _ _)
  have hHBig (p : ℕ) (hp : p ∈ H) : 10 ^ 45 < p := (Finset.mem_filter.mp (hHG hp)).2
  have small_le_card_minus_large {U : Finset ℕ} (hU : U ⊆ T)
      (hSmall : ∀ p ∈ U, p ≤ 10 ^ 45) : U.card + G.card ≤ T.card := by
    have hSub : G ⊆ T \ U := by
      intro p hp
      obtain ⟨hpT, hpLarge⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpT, fun hpU => (hSmall p hpU).not_gt hpLarge⟩
    have hCards := Finset.card_sdiff_add_card_eq_card hU
    have hLarge := Finset.card_le_card hSub
    omega
  obtain ⟨V, hVT, hVCard, hVSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  change V ⊆ T at hVT
  have hLo := small_le_card_minus_large hVT
    (fun p hp => (hVSmall p hp).le.trans (by decide))
  have hNeed : 10 ≤ T.card := by omega
  have hTail (D : Finset ℕ) (j L : ℕ) (hj : j ≤ 9) (hDP : D ⊆ P)
      (hDCard : D.card = C.card + j) (hShort : ∀ p ∈ D \ C, p < 10 ^ 39)
      (hL : 0 < L) (hLHi : L ≤ 10 ^ 30) (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) := by
    have hAfter : H ⊆ P \ D := by
      intro p hp
      obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hHT hp)
      have hpHi : 10 ^ 39 ≤ p := (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45).trans (hHBig p hp).le
      exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD => (hShort p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge hpHi⟩
    have hBudget : (P \ D).card + 1 ≤ (12 - j) + H.card := by
      have hTotal := Finset.card_sdiff_add_card_eq_card hCoreP
      change T.card + C.card = P.card at hTotal
      have hSplit := Finset.card_sdiff_add_card_eq_card hDP
      omega
    refine abundance_tail_le_pow_of_grouped_weights hAfter hBudget
      (fun p hp => (hHBig p hp).le) (by decide) hL hFloor ?_
    rw [hHCard]
    exact ((pow_le_pow_right₀ (weight_one (10 ^ 45)) hKHi).trans
      (by decide +kernel : W (10 ^ 45) ^ 9 ≤ W (10 ^ 30))).trans
      (weight_antitone_of_pos hL hLHi)
  obtain ⟨U, hUT, hUCard, hUSmall, hWeight⟩ :=
    far_tenth_bound_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent hNeed hTail
  change U ⊆ T at hUT
  have hSlots := small_le_card_minus_large hUT
    (fun p hp => (hUSmall p hp).le.trans (by decide))
  exact ⟨by omega, U, hUT, hUCard, hUSmall, hWeight⟩

/-- Seven large exterior weights allow the short twelve-place traversal
for any far profile with at most eighteen exteriors. -/
theorem core45_far_ten_small_of_seven_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → 7 ≤ G.card → G.card ≤ 8 ∧
      ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806 := by
  intro P C T G hCount hG
  exact core45_far_ten_small_prefix_of_large_budget (k := 7) h hS hm4 he4 hb hCore hAbsent
    (Nat.add_le_add_right hCount 1) (by decide) (by decide) hG

/-- Nine large exteriors allow a ten-element small prefix whose product
is bounded by the existing nine-element prefix and one more small exterior. -/
theorem core45_far_ten_small_prefix_with_nine_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 9 ≤ G.card → ∃ U ⊆ S, U.card = 10 ∧ (∏ p ∈ U, p) ≤ 10 ^ 250 := by
  intro P T S G hCount hG
  obtain ⟨_, V, hVT, hVCard, hVSmall, _⟩ :=
    core45_far_ten_small_prefix_of_large_budget (k := 9) h hS hm4 he4 hb hCore hAbsent
      (Nat.add_le_add_right hCount 1) (by decide) (by decide) hG
  obtain ⟨U, hUS, hUCard, hUProd⟩ := core45_far_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hOutside : ¬ V ⊆ U := by
    intro hVU
    have := Finset.card_le_card hVU
    omega
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr hOutside
  obtain ⟨hxV, hxU⟩ := Finset.mem_sdiff.mp hx
  have hxHi : x ≤ 10 ^ 30 := (hVSmall x hxV).le.trans (by decide)
  have hxS : x ∈ S := Finset.mem_filter.mpr
    ⟨hVT hxV, hxHi.trans (by decide)⟩
  refine ⟨insert x U, Finset.insert_subset hxS hUS, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxU, hUCard]
  · rw [Finset.prod_insert hxU]
    calc
      _ ≤ 10 ^ 30 * 10 ^ 220 := Nat.mul_le_mul hxHi hUProd
      _ = (10 : ℕ) ^ 250 := (pow_add _ _ _).symm

#print axioms core45_far_ten_small_prefix_of_large_budget
#print axioms core45_far_ten_small_of_seven_large
#print axioms core45_far_ten_small_prefix_with_nine_large_at_twenty

end OMA.Erdos1052Z11FarTenSmallOfSevenLarge
