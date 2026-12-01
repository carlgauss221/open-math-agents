import Erdos1052Z11ExcludeAtMostSixLarge
import Erdos1052Z11FarEightTailCap
import Erdos1052Z11RefinedFarNineCatalog
import Erdos1052Z11RefinedFarNineWithTailCap
import Erdos1052Z11TwelveNinthSupplyingCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEighteenNinePrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeAtMostSixLarge (core45_at_least_seven_large_at_eighteen)
open OMA.Erdos1052Z11FarEightTailCap (grouped_exterior_tail_cap)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11RefinedFarNineCatalog (refined_far_nine_mem_far_nine_prime_list)
open OMA.Erdos1052Z11RefinedFarNineWithTailCap (refined_far_nine_of_short_tail_cap)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelve_ninth_candidate_of_support)
open OMA.Erdos1052Z11TwelveNinthSupplyingCases (ninth_earlier_of_prefix)
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- Seven large exterior factors suffice to put nine small far exteriors in
one common catalog for the two cores. -/
theorem core45_far_nine_in_catalog_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 34)
    T.card ≤ 18 → ∃ U ⊆ S, U.card = 9 ∧ ∀ p ∈ U, p ∈ farNinePrimeList := by
  intro C P T S hCount
  let G := T.filter (fun p => 10 ^ 45 < p)
  have hSeven : 7 ≤ G.card := core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCoreP
  obtain ⟨H, hHG, hHCard⟩ := Finset.exists_subset_card_eq hSeven
  have hTail (D : Finset ℕ) (j L : ℕ) (_hj : j ≤ 9) (hDP : D ⊆ P)
      (hDCard : D.card = C.card + j) (hShort : ∀ p ∈ D \ C, p < 10 ^ 39)
      (hL : 0 < L) (hLHi : L ≤ 10 ^ 30) (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) :=
    grouped_exterior_tail_cap (k := 7) (B := 10 ^ 45) hCoreP hCount
      (hHG.trans (Finset.filter_subset _ _)) hHCard (fun _ hp => (Finset.mem_filter.mp (hHG hp)).2)
      hDP hDCard (fun p hp => (hShort p hp).le.trans (by decide)) (by decide) hL hFloor
      ((by decide +kernel : W (10 ^ 45) ^ 7 ≤ W (10 ^ 30)).trans
        (weight_antitone_of_pos hL hLHi))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
    hPair, hrList, hsList, htList, huList, hvList, hwList, _, _, _,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, htHi, huHi, hvHi, _, hyHi,
    _, _, _, _, _, _, _, _, _, _, hyShape, _, hyCoreSupport⟩ :=
      refined_far_nine_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent hTail
  have hD1 : C ⊆ insert p C := Finset.subset_insert p C
  have hD2 := hD1.trans (Finset.subset_insert q _)
  have hD3 := hD2.trans (Finset.subset_insert r _)
  have hD4 := hD3.trans (Finset.subset_insert s _)
  have hD5 := hD4.trans (Finset.subset_insert t _)
  have hD6 := hD5.trans (Finset.subset_insert u _)
  have hD7 := hD6.trans (Finset.subset_insert v _)
  have hD8 := hD7.trans (Finset.subset_insert w _)
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  have hyOutC : y ∉ C := fun hyC => hyOut (hD8 hyC)
  have hEarlier := ninth_earlier_of_prefix hb hPair hrList hsList htList huList hvList hwList hrs
  obtain ⟨hyList, _⟩ := twelve_ninth_candidate_of_support hP E hm4 he4 hb hCoreP hyP hyOutC
    hEarlier hwList hwy hyHi hyShape hyCoreSupport
  let xs : List ℕ := [p,q,r,s,t,u,v,w,y]
  let U := xs.toFinset
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hCard : U.card = 9 := List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)
  have hCat := refined_far_nine_mem_far_nine_prime_list hb hPair hrList hsList htList huList
    hvList hwList hyList hrs htHi huHi hvHi hyHi
  have hyShort : y ≤ 10 ^ 34 := hyHi.le.trans (by decide)
  have memSmall {D : Finset ℕ} {x : ℕ} (hCD : C ⊆ D) (hx : x ∈ P \ D)
      (hxHi : x ≤ y) : x ∈ S := by
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxP, fun hxC => hxOut (hCD hxC)⟩,
      hxHi.trans hyShort⟩
  refine ⟨U, ?_, hCard, ?_⟩
  · intro x hx
    simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memSmall (Finset.Subset.refl C) hp (by omega)
    · exact memSmall hD1 hq (by omega)
    · exact memSmall hD2 hr (by omega)
    · exact memSmall hD3 hs (by omega)
    · exact memSmall hD4 ht (by omega)
    · exact memSmall hD5 hu (by omega)
    · exact memSmall hD6 hv (by omega)
    · exact memSmall hD7 hw hwy.le
    · exact memSmall hD8 hy le_rfl
  · intro x hx
    apply hCat x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    simpa only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] using hx

#print axioms core45_far_nine_in_catalog_at_eighteen

end OMA.Erdos1052Z11FarEighteenNinePrefix
