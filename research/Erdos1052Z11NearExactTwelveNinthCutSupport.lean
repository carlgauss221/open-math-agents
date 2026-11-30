import Erdos1052Z11NearExactTwelveSeedPrimesSupport
import Erdos1052Z11NearExactTwelveExtendedCountCap
import Erdos1052Z11NearExactTenSixthSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveNinthCutSupport

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExcludeNearExactTen (near_twelve_exterior_primes)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTwelveExtendedCountCap (minimum_lt_count_cutoff_through_10_pow_37)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

/-- Once the threshold after eight is through 10^37, the two seed primes
are precisely the remaining primes other than the ninth minimum. -/
theorem ninth_cut_of_threshold {n b c x y : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (hDistinct : xs.Nodup)
    (hTail : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      let C := insert c (coreWith2179742219647188991 b)
      let D := C ∪ xs.toFinset
      (∀ r ∈ xs, r ∈ P \ C) ∧ (P \ D).card = 3 ∧ x ∈ P \ D ∧ y ∈ P \ D)
    (hxy : x ≠ y) (hxLo : 10 ^ 41 ≤ x) (hyLo : 10 ^ 39 ≤ y)
    (hThreshold : lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b) ∪ xs.toFinset
    ∃ z ∈ P \ D, z < remainingCountCutoff 3 (nearPrefixProducts b c xs) ∧
      z < 3 * 10 ^ 37 + 7 ∧ z < x ∧ z < y ∧ ((P \ D).erase z = {x,y}) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  let D := C ∪ xs.toFinset
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hCP : C ⊆ P := Finset.insert_subset hcP hCoreP
  obtain ⟨hOutside,hCard,hx,hy⟩ := hTail
  have hDP : D ⊆ P := Finset.union_subset hCP fun p hp =>
    (Finset.mem_sdiff.mp (hOutside p (List.mem_toFinset.mp hp))).1
  obtain ⟨hDen,hWeight⟩ := near_prefix_products_data hP hb hc hCP hDistinct hOutside
  have hm := (near_twelve_exterior_primes h hS hm4 he4 hb hCore hc hcD).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  let hNonempty : (P \ D).Nonempty := ⟨x,hx⟩
  let z := (P \ D).min' hNonempty
  have hz : z ∈ P \ D := Finset.min'_mem _ _
  have hzMin (d : ℕ) (hd : d ∈ P \ D) : z ≤ d := Finset.min'_le _ _ hd
  have hzCut := minimum_lt_count_cutoff_through_10_pow_37 hP E ((by decide : 414 ≤ 422).trans hm)
    he hDP hCard (by decide) (by decide) hz hzMin hDen hWeight hThreshold
  have hzLo : z < 3 * 10 ^ 37 + 7 := by
    unfold remainingCountCutoff at hzCut
    omega
  have hzx : z < x := (hzLo.trans (by decide : 3 * 10 ^ 37 + 7 < 10 ^ 41)).trans_le hxLo
  have hzy : z < y := (hzLo.trans (by decide : 3 * 10 ^ 37 + 7 < 10 ^ 39)).trans_le hyLo
  have hPair : ({x,y} : Finset ℕ) ⊆ (P \ D).erase z :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hzx.ne',hx⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hzy.ne',hy⟩))
  have hPairCard : ({x,y} : Finset ℕ).card = 2 := by simp [hxy]
  have hEraseCard : ((P \ D).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hz,hCard]
  exact ⟨z,hz,hzCut,hzLo,hzx,hzy,(Finset.eq_of_subset_of_card_le hPair (by omega)).symm⟩

end OMA.Erdos1052Z11NearExactTwelveNinthCutSupport

#print axioms OMA.Erdos1052Z11NearExactTwelveNinthCutSupport.ninth_cut_of_threshold
