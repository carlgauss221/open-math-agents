import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarTenSmallOfSevenLarge
import Erdos1052Z11FarTenthSuccessorShape
import Erdos1052Z11FarTenthShapeCatalog

namespace OMA.Erdos1052Z11FarTwentyTenthMinimum

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_prefix_with_minima)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_prefix_of_large_budget)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarTenthSuccessorShape
  (core45_far_tenth_successor_shape far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList far_tenth_shape_mem)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- The ten least exteriors of the far nine-large profile come from the checked
prefix and successor catalogs. -/
theorem core45_far_twenty_tenth_minimum_in_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ q ∈ U, q ∈ farNinePrimeList) ∧
        (∀ q ∈ U, ∀ p ∈ S \ U, q < p) ∧
        ∃ x ∈ S \ U, (∀ p ∈ T \ U, x ≤ p) ∧ x ∈ farTenthShapeList := by
  intro P T S G hCount hG9
  let C := coreWith2179742219647188991 b
  obtain ⟨U,hUS,hUCard,_,hUCatalog,p,q,r,s,t,u,v,w,y,
    hUEq,_,_,_,_,_,hpq,hqr,hrs,hst,htu,huv,hvw,hwy,
    _,_,_,_,_,_,_,_,_,hOrder⟩ := core45_far_nine_prefix_with_minima h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hOrdered (a : ℕ) (ha : a ∈ U) (d : ℕ) (hd : d ∈ S \ U) : a < d := by
    have hdS := (Finset.mem_sdiff.mp hd).1
    have hdy : d ∈ S \ ([p, q, r, s, t, u, v, w] : List ℕ).toFinset := by
      refine Finset.mem_sdiff.mpr ⟨hdS, ?_⟩
      intro hMem
      apply (Finset.mem_sdiff.mp hd).2
      rw [hUEq]
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
      tauto
    have hYMin : y ≤ d := hOrder 8 (by decide) d hdy
    have hyU : y ∈ U := by rw [hUEq]; simp
    have hyNe : y ≠ d := fun hEq => (Finset.mem_sdiff.mp hd).2 (hEq ▸ hyU)
    rw [hUEq] at ha
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  obtain ⟨_,V,hVT,hVCard,hVHi,_⟩ := core45_far_ten_small_prefix_of_large_budget
    (k := 9) h hS hm4 he4 hb hCore hAbsent (by omega : T.card + 1 ≤ 12 + 9)
    (by decide) (by decide) (show 9 ≤ G.card by omega)
  have hVU : ¬ V ⊆ U := by
    intro hSub
    have hCards := Finset.card_le_card hSub
    omega
  obtain ⟨a,haV,haU⟩ : ∃ a ∈ V, a ∉ U := by simpa [Finset.subset_iff] using hVU
  let D := P \ (C ∪ U)
  have hD : T \ U = D := by
    ext d
    simp only [T,D,C,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have haD : a ∈ D := hD ▸ Finset.mem_sdiff.mpr ⟨hVT haV, haU⟩
  let x := D.min' ⟨a,haD⟩
  have hxD : x ∈ D := Finset.min'_mem _ _
  have hxMin (d : ℕ) (hd : d ∈ D) : x ≤ d := Finset.min'_le _ _ hd
  have hxHi : x < 52 * 10 ^ 28 := (hxMin a haD).trans_lt (hVHi a haV)
  have hxS : x ∈ S \ U := by
    have hxTU := Finset.mem_sdiff.mp (hD.symm ▸ hxD)
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hxTU.1,hxHi.le.trans (by decide)⟩,hxTU.2⟩
  have hpU : p ∈ U := by rw [hUEq]; simp
  have hxLo : 58922351164924629223 ≤ x :=
    (far_nine_prime_list_floor (hUCatalog p hpU)).trans (hOrdered p hpU x hxS).le
  have hUT : U ⊆ T := hUS.trans (Finset.filter_subset _ _)
  obtain ⟨a',j,M,ha',_,hj,hShape,hM⟩ := core45_far_tenth_successor_shape
    h hS hm4 he4 hb hCore hUT hUCatalog hxD hxMin hxHi
  have hMCatalog : M ∈ farSmallBinaryCoreMultiplierList b ∨
      ∃ d ∈ farNinePrimeList, ∃ k ∈ farTwoFreeMultiplierList, M = d * k :=
    hM.imp_right (fun ⟨d,hd,k,hk,hEq⟩ => ⟨d,hUCatalog d hd,k,hk,hEq⟩)
  have hxCatalog : x ∈ farTenthShapeList :=
    far_tenth_shape_mem hxLo hxHi ha' hj hMCatalog hShape
  exact ⟨U,hUS,hUCard,hUCatalog,hOrdered,x,hxS,
    fun d hd => hxMin d (hD ▸ hd),hxCatalog⟩

#print axioms core45_far_twenty_tenth_minimum_in_catalog

end OMA.Erdos1052Z11FarTwentyTenthMinimum
