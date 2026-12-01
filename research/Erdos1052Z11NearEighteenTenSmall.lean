import Erdos1052Z11FarEightTailCap
import Erdos1052Z11ExcludeAtMostSixLarge
import Erdos1052Z11Core45EighteenExteriorPrimes
import Erdos1052Z11SixteenExteriorPrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighteenTenSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap)
open OMA.Erdos1052Z11FarEightTailCap (grouped_exterior_tail_cap)
open OMA.Erdos1052Z11ExcludeAtMostSixLarge (core45_at_least_seven_large_at_eighteen)
open OMA.Erdos1052Z11Core45EighteenExteriorPrimes (core45_requires_eighteen_exteriors)
open OMA.Erdos1052Z11NearFourteenElevenSmall (near_ten_small_with_ninth_gap_of_tail_cap)
open OMA.Erdos1052Z11SixteenExteriorPrimes (near_fourteen_gap_profiles_checked)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 512

/-- Grouping seven large exterior weights gives the checked close-profile
tail budget with at most eighteen exteriors. -/
theorem core45_near_eighteen_effective_tail_cap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 18 → D ⊆ P ∧ NearEffectiveTailCap P D := by
  intro P C D hCount
  let G := (P \ C).filter (fun p => 10 ^ 45 < p)
  have hSeven : 7 ≤ G.card := core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨H, hHG, hHCard⟩ := Finset.exists_subset_card_eq hSeven
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨hc2, Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩,
    by simpa using hc11⟩
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem hcC
  have hcSmall : c ≤ (10 : ℕ) ^ 45 := (by decide +kernel : ∀ c ∈ closePrimes, c ≤ 10 ^ 45) c hc
  refine ⟨Finset.insert_subset hcP hCP, ?_⟩
  intro A j L hDA hAP hACard hSmall hL hLHi hFloor
  have hASize : A.card = C.card + (j + 1) := by rw [hACard, hDCard]; omega
  have hShort (p : ℕ) (hp : p ∈ A \ C) : p ≤ (10 : ℕ) ^ 45 := by
    obtain ⟨hpA, hpC⟩ := Finset.mem_sdiff.mp hp
    by_cases hpD : p ∈ D
    · rcases Finset.mem_insert.mp hpD with rfl | hpC'
      · exact hcSmall
      · exact (hpC hpC').elim
    · exact (hSmall p (Finset.mem_sdiff.mpr ⟨hpA, hpD⟩)).le.trans (by decide)
  have hGroup : W (10 ^ 45) ^ 7 ≤ W L :=
    (by decide +kernel : W (10 ^ 45) ^ 7 ≤ W (10 ^ 38)).trans
      (weight_antitone_of_pos hL hLHi)
  have hCap := grouped_exterior_tail_cap (H := H) hCP hCount (hHG.trans (Finset.filter_subset _ _))
    hHCard (fun p hp => (Finset.mem_filter.mp (hHG hp)).2) hAP hASize hShort
    (by decide : 0 < (10 : ℕ) ^ 45) hL hFloor hGroup
  rwa [show 19 - 7 - (j + 1) = 11 - j by omega] at hCap

/-- The close-prime profiles with at most eighteen exteriors have a ten-prime
prefix of controlled product, weight, and remaining abundance gap. -/
theorem core45_near_eighteen_ten_small_with_gap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 18 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 ∧ (∏ p ∈ U, p) ≤ 10 ^ 265 ∧
      (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) := by
  intro P C T hCount
  obtain ⟨hDP, hTail⟩ := core45_near_eighteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  exact near_ten_small_with_ninth_gap_of_tail_cap h hS hm4 he4 hb hCore hc hcD
    (near_fourteen_gap_profiles_checked (n := n) hb hc) hCount hDP hTail

/-- In a close profile with at most eighteen exteriors, seven or eight
exceed 10^45 and the others have bounded product and binary weight. -/
theorem core45_near_eighteen_large_and_small {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → T.card = 18 ∧ 7 ≤ G.card ∧ G.card ≤ 8 ∧
      (∏ p ∈ S, p) ≤ 10 ^ 310 ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 989 := by
  intro P T S G hCount
  have hTCard : T.card = 18 := hCount.antisymm (core45_requires_eighteen_exteriors h hS hm4 he4 hb hCore)
  have hG : 7 ≤ G.card := core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight, hUProd, _⟩ :=
    core45_near_eighteen_ten_small_with_gap h hS hm4 he4 hb hCore hc hcD hCount
  have hUS : U ⊆ S := fun p hp =>
    Finset.mem_filter.mpr ⟨hU hp, (hUSmall p hp).le.trans (by decide)⟩
  have hSumCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSLo := Finset.card_le_card hUS
  have hRest : (S \ U).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hUS]; omega
  have hRestProd : (∏ p ∈ S \ U, p) ≤ (10 : ℕ) ^ 45 := calc
    _ ≤ ∏ _p ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := by simp
    _ ≤ _ := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ) ^ 45) hRest
  have hVal (p : ℕ) (hp : p ∈ S \ U) : padicValNat 2 (p + 1) ≤ 149 := by
    by_contra! hTooLarge
    have hDvd : (2 : ℕ) ^ 150 ∣ p + 1 :=
      (pow_dvd_pow 2 (by omega : 150 ≤ padicValNat 2 (p + 1))).trans pow_padicValNat_dvd
    have hHi : p + 1 < (2 : ℕ) ^ 150 :=
      (Nat.add_le_add_right (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2 1).trans_lt
        (by decide)
    exact hHi.not_ge (Nat.le_of_dvd (Nat.succ_pos p) hDvd)
  have hRestVal : (∑ p ∈ S \ U, padicValNat 2 (p + 1)) ≤ 149 := calc
    _ ≤ ∑ _p ∈ S \ U, 149 := Finset.sum_le_sum hVal
    _ = (S \ U).card * 149 := by simp
    _ ≤ _ := by omega
  refine ⟨hTCard, hG, by omega, ?_, ?_⟩
  · rw [← Finset.prod_sdiff hUS]
    exact (Nat.mul_le_mul hRestProd hUProd).trans_eq (pow_add 10 45 265).symm
  · rw [← Finset.sum_sdiff hUS]
    omega

#print axioms core45_near_eighteen_effective_tail_cap
#print axioms core45_near_eighteen_ten_small_with_gap
#print axioms core45_near_eighteen_large_and_small

end OMA.Erdos1052Z11NearEighteenTenSmall
