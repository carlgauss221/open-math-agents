import Erdos1052Z11NearOneParentCompositeElevenLowRows
import Erdos1052Z11NearOneParentCompositeElevenUpperRows
import Erdos1052Z11NearParentCatalogCompositeEleven
import Erdos1052Z11NearTwoParentCompositeEleven
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNoSmallCompositeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (lastSmallSuccessorCap nearLastSmallMultipliersAtPower near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearLastSmallParentProducts (near_last_parent_mem)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
  (not_dvd_composite_eleven_of_checked_candidate)
open OMA.Erdos1052Z11NearTwoParentCompositeEleven
  (core45_near_last_small_composite_eleven_seed_one_parent_at_twenty)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
  (oneParentCompositeElevenRow one_parent_composite_eleven_check_of_row)
open OMA.Erdos1052Z11NearOneParentCompositeElevenLowRows (one_parent_composite_eleven_low_row_checked)
open OMA.Erdos1052Z11NearOneParentCompositeElevenUpperRows (one_parent_composite_eleven_upper_row_checked)
open OMA.Erdos1052Z11NearParentCatalogCompositeEleven (near_parent_catalog_not_dvd_composite_eleven)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem checked_of_one_parent_shape {b c j x p : ℕ} {D : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hj : j ≤ 42) (hEven : j % 2 = 0)
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hpLo : 25364273089539473407 ≤ p)
    (hD : D ⊆ availableFactors b c) (hx : x ≤ 10 ^ 45 - 36)
    (hShape : x + 1 = 2 * 11 ^ j * p * ∏ d ∈ D, d) :
    coreOnlyCompositeElevenCheck x = true := by
  let m := 2 * 11 ^ j * ∏ d ∈ D, d
  have hEq : x + 1 = m * p := by
    calc
      _ = 2 * 11 ^ j * p * ∏ d ∈ D, d := hShape
      _ = _ := by dsimp only [m]; ac_rfl
  obtain ⟨_,_,_,_,hCoreFloor⟩ := available_factors_data hb hc
  have hProdPos : 0 < ∏ d ∈ D, d :=
    Finset.prod_pos fun d hd => (by decide : 0 < (907039141 : ℕ)).trans_le (hCoreFloor d (hD hd))
  have hmPos : 0 < m := Nat.mul_pos (by positivity) hProdPos
  have hpPos : 0 < p := (by decide : 0 < (25364273089539473407 : ℕ)).trans_le hpLo
  have hFit : m * p ≤ 10 ^ 45 - 35 := hEq ▸ (by omega : x + 1 ≤ 10 ^ 45 - 35)
  have hMFit : m ≤ lastSmallSuccessorCap :=
    (Nat.le_mul_of_pos_right m hpPos).trans (hFit.trans (by decide +kernel))
  have hm : m ∈ nearLastSmallMultipliersAtPower b c j :=
    near_last_small_multiplier_mem hb hc hD hMFit
  have hRow : oneParentCompositeElevenRow j = true := by
    by_cases hSix : 6 ≤ j
    · exact one_parent_composite_eleven_upper_row_checked hSix hj hEven
    · exact one_parent_composite_eleven_low_row_checked (by omega)
  have hCell := one_parent_composite_eleven_check_of_row hRow hb hc hmPos hm
    (near_last_parent_mem hp) hpLo hFit
  have hSub : m * p - 1 = x := by omega
  simpa only [hSub] using hCell

/-- In the close nine-large profile, a composite eleven half-index has
all its normalized eleven-seed factors among the large exteriors. -/
theorem core45_near_no_small_eleven_of_composite_half_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 9 → ¬ (e / 2).Prime →
      (∀ p ∈ S, ¬ p ∣ 1 + 11 ^ e) ∧ (∏ p ∈ G.filter (fun d => d ∣ Y), p) = Y := by
  intro P C T S G e Y hCount hNine hComp
  obtain ⟨U,_,_,_,hCatalog,x,hxOut,hOnly,hxPrime,hxCut,hShape⟩ :=
    core45_near_last_small_composite_eleven_seed_one_parent_at_twenty
      h hS hm4 he4 hb hCore hc hcD hCount hNine hComp
  have ht : e / 2 ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have he : 2 * (e / 2) = e := by change e % 4 = 2 at he4; omega
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hxLo : 25364273089539473407 ≤ x := by
    obtain ⟨hxP,hxC⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxOut).1
    exact (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP x hxP hxC).1
  have hNoX : ¬ x ∣ 1 + 11 ^ e := by
    intro hxDvd
    obtain ⟨j,hj,hEven,p,hpU,hpLo,D,hD,_,hSucc⟩ := hShape hxDvd
    have hCheck := checked_of_one_parent_shape hb hc hj hEven
      (hCatalog p (Finset.mem_of_mem_erase hpU)) hpLo hD hxCut hSucc
    exact not_dvd_composite_eleven_of_checked_candidate hxPrime hxLo hxCut ht hCheck
      (he.symm ▸ hxDvd)
  have hNoSmall (p : ℕ) (hpS : p ∈ S) : ¬ p ∣ 1 + 11 ^ e := by
    by_cases hpU : p ∈ U
    · have hpPrime := hPrimeT p (Finset.mem_of_mem_filter _ hpS)
      intro hpDvd
      exact near_parent_catalog_not_dvd_composite_eleven hpPrime
        (near_last_parent_mem (hCatalog p hpU)) ht (he.symm ▸ hpDvd)
    · have hpLeft : p ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpS,hpU⟩
      rw [hOnly] at hpLeft
      rw [Finset.mem_singleton.mp hpLeft]
      exact hNoX
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hFilter : T.filter (fun p => p ∣ Y) = G.filter (fun p => p ∣ Y) := by
    ext p
    simp only [Finset.mem_filter, G]
    constructor
    · rintro ⟨hp,hpY⟩
      have hBig : 10 ^ 45 < p := lt_of_not_ge fun hSmall =>
        (hNoSmall p (Finset.mem_filter.mpr ⟨hp,hSmall⟩)) (hpY.trans hRaw)
      exact ⟨⟨hp,hBig⟩,hpY⟩
    · rintro ⟨⟨hp,_⟩,hpY⟩
      exact ⟨hp,hpY⟩
  exact ⟨hNoSmall,hFilter ▸ prime_divisor_filter_product_eq hPrimeT hYDiv⟩

#print axioms core45_near_no_small_eleven_of_composite_half_at_twenty

end OMA.Erdos1052Z11NearNoSmallCompositeEleven
