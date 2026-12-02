import Erdos1052Z11NearSevenLargeAtEighteen
import Erdos1052Z11NearTenLargeGapAtTwenty
import Erdos1052Z11FarExcludeTenLargeAtTwenty
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap)
open OMA.Erdos1052Z11NearEightLargeActualNinth (core45_near_actual_ninth_of_tail_cap)
open OMA.Erdos1052Z11NearEightLargeClosureOfChecks (near_contradiction_of_checked_ninth)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (near_eight_large_profiles_checked)
open OMA.Erdos1052Z11NearTenLargeGapAtTwenty (core45_raw_gap_lt_sixteen_of_ten_large)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_at_most_ten_large_at_twenty)
open OMA.Erdos1052Z11FarExcludeTenLargeAtTwenty (core45_far_at_most_nine_large_at_twenty)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

/-- Nine large exterior weights can be grouped to keep the same
close-profile tail bound with up to twenty exteriors. -/
theorem core45_near_twenty_effective_tail_cap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    let D := insert c C
    T.card ≤ 20 → 9 ≤ G.card → D ⊆ P ∧ NearEffectiveTailCap P D := by
  intro P C T G D hCount hNine
  obtain ⟨H, hHG, hHCard⟩ := Finset.exists_subset_card_eq hNine
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨hc2, Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩,
    by simpa using hc11⟩
  have hcSmall : c ≤ (10 : ℕ) ^ 45 :=
    (by decide +kernel : ∀ c ∈ closePrimes, c ≤ 10 ^ 45) c hc
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem hcC
  refine ⟨Finset.insert_subset hcP hCP, ?_⟩
  intro A j L _ hAP hACard hSmall hL hLHi hFloor
  have hHB : ∀ p ∈ H, 10 ^ 45 < p := fun p hp => (Finset.mem_filter.mp (hHG hp)).2
  have hH : H ⊆ P \ A := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp (hHG hp)).1
    refine Finset.mem_sdiff.mpr ⟨hpP, fun hpA => ?_⟩
    by_cases hpD : p ∈ D
    · rcases Finset.mem_insert.mp hpD with rfl | hpC'
      · exact (hHB _ hp).not_ge hcSmall
      · exact hpC hpC'
    · exact (hHB _ hp).not_ge
        ((hSmall p (Finset.mem_sdiff.mpr ⟨hpA, hpD⟩)).le.trans (by decide))
  have hTotal : T.card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
  have hTailSize := Finset.card_sdiff_add_card_eq_card hAP
  have hSize : (P \ A).card + 1 ≤ 11 - j + H.card := by omega
  refine abundance_tail_le_pow_of_grouped_weights hH hSize
    (fun p hp => (hHB p hp).le) (by decide : 0 < (10 : ℕ) ^ 45) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 45) ^ 9 ≤ W (10 ^ 38)).trans
    (weight_antitone_of_pos hL hLHi)

/-- The previously certified ninth windows also exclude ten large exteriors
in the close profile with at most twenty exteriors. -/
theorem core45_near_exclude_ten_large_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card ≠ 10 := by
  intro P T G hCount hTen
  obtain ⟨hDP, hTail⟩ := core45_near_twenty_effective_tail_cap
    h hS hb hCore hc hcD hCount (show 9 ≤ G.card by omega)
  obtain ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,hDen8,hzCatalog,_,hwz,hzAbove,
    _,hzHi,huHi,hwHi,hModV,hModW,hU,hUCard,_,hSmall,_,hRatio⟩ :=
    core45_near_actual_ninth_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  have hGap := core45_raw_gap_lt_sixteen_of_ten_large h hS hm4 he4 hb hCore hCount hTen hU hUCard
    (fun a ha => (hSmall a ha).le.trans (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45))
  rw [hRatio] at hGap
  exact near_contradiction_of_checked_ninth (n := n) hb hc (near_eight_large_profiles_checked hb hc)
    hCat hOuter hOrder hDen8 hzCatalog hwz hzAbove hGap hzHi huHi hwHi hModV hModW

/-- In either 45-prime core, at most twenty exteriors leave at most nine
exceeding 10^45. -/
theorem core45_at_most_nine_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card ≤ 9 := by
  intro P T G hCount
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    have hUpper : G.card ≤ 10 := core45_at_most_ten_large_at_twenty h hS hm4 he4 hb hCore hCount
    have hNotTen : G.card ≠ 10 :=
      core45_near_exclude_ten_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount
    omega
  · exact core45_far_at_most_nine_large_at_twenty h hS hm4 he4 hb hCore
      (fun c hc hcD => hClose ⟨c, hc, hcD⟩) hCount

#print axioms core45_near_twenty_effective_tail_cap
#print axioms core45_near_exclude_ten_large_at_twenty
#print axioms core45_at_most_nine_large_at_twenty

end OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty
