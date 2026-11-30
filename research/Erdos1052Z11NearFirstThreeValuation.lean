import Erdos1052Z11NearThirdExterior
import Erdos1052Z11NearThreeValuationCatalog
import Erdos1052Z11OutsideCountLowerBinaryOneExtra
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFirstThreeValuation

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data near_core_twopow_dvd)
open OMA.Erdos1052Z11NearThirdExterior (near_third_exterior_cases)
open OMA.Erdos1052Z11NearThreeValuationCatalog (near_first_three_not_all_one_mod_four)
open OMA.Erdos1052Z11OutsideCountLowerBinaryOneExtra (binary_ge_core_add_card_succ)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- Some exterior prime contributes at least two to the binary valuation. -/
theorem close_valuation_ge_count_add_410 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    410 + (P \ C).card ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p,hp,q,hq,r,hr,hpList,hqList,hrList,_⟩ :=
    near_third_exterior_cases h hS hm4 he4 hb hCore hc hcD
  change p ∈ P \ C at hp
  change q ∈ P \ insert p C at hq
  change r ∈ P \ insert q (insert p C) at hr
  have hqOut : q ∈ P \ C := by
    obtain ⟨hqP,hqNot⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨hqP, fun hqC => hqNot (Finset.mem_insert_of_mem hqC)⟩
  have hrOut : r ∈ P \ C := by
    obtain ⟨hrP,hrNot⟩ := Finset.mem_sdiff.mp hr
    exact Finset.mem_sdiff.mpr ⟨hrP, fun hrC =>
      hrNot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrC))⟩
  have hNotAll := near_first_three_not_all_one_mod_four hb hc hpList hqList hrList
  have hExists : ∃ x ∈ P \ C, x % 4 = 3 := by
    by_contra! hNone
    have hOne (x : ℕ) (hx : x ∈ P \ C) : x % 4 = 1 := by
      obtain ⟨hqPrime,hqTwo⟩ := hP x (Finset.mem_sdiff.mp hx).1
      have hOdd := Nat.odd_iff.mp (hqPrime.odd_of_ne_two hqTwo)
      have hNotThree := hNone x hx
      omega
    exact hNotAll ⟨hOne p hp,hOne q hqOut,hOne r hrOut⟩
  obtain ⟨x,hx,hxMod⟩ := hExists
  have hBound := binary_ge_core_add_card_succ hP E hm4 he4
    (Finset.insert_subset hcP hCoreP) (near_core_twopow_dvd hb hc) hx hxMod
  change 409 + (P \ C).card + 1 ≤ padicValNat 2 n at hBound
  change 410 + (P \ C).card ≤ padicValNat 2 n
  omega

end OMA.Erdos1052Z11NearFirstThreeValuation
