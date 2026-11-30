import Erdos1052Z11NearModuloCoverage
import Erdos1052Z11NearFourteenElevenSmall
import Erdos1052Z11NearSquareExclusionSupport

namespace OMA.Erdos1052Z11NearModuloOrderedGap

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareHead_mem)
open OMA.Erdos1052Z11NearSquareTraversal (squareHeadCheck)
open OMA.Erdos1052Z11NearSquareExclusionSupport (eighth_gap_check_of_head_catalogs)
open OMA.Erdos1052Z11SquareNinthGap (square_ninth_gap_bound_of_check)
open OMA.Erdos1052Z11NearModuloTraversal (thresholdHeadCheck thresholdProfileCheck)
open OMA.Erdos1052Z11NearModuloCoverage (ninth_gap_of_modulo_head)
open OMA.Erdos1052Z11NearSquareModulusGate
  (square_seventh_modulo_of_minimum square_eighth_modulo_of_minimum)
open OMA.Erdos1052Z11NearFourteenElevenSmall (NearOrderedNinthGap)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

private theorem minimum_candidate_floor {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearMinimumCandidates b c) :
    41000000000000000000 ≤ p :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ p ∈ nearMinimumCandidates b c, 41000000000000000000 ≤ p) b hb c hc p hp

/-- Each head may supply the ordered-window gap through either verified check. -/
theorem near_ordered_ninth_gap_of_mixed_head_checks {n b c : ℕ}
    (hChecks : ∀ head ∈ squareHeads b c,
      squareHeadCheck b c head = true ∨ thresholdHeadCheck b c head = true) :
    NearOrderedNinthGap n b c := by
  unfold NearOrderedNinthGap
  intro p q r s t u v w z
  dsimp only
  intro hP E hNo11 hm4 he4 hb hc hCP hCat hOuter hOrder hw hwMin huHi hwHi _ hDen7 hwPos hGap hwz hz hwOrder
  have hHead := squareHead_mem hCat.first hCat.second hCat.third hCat.firstCut hCat.secondCut hCat.thirdCut
  rcases hChecks (p,q,r) hHead with hLegacy | hModulo
  · exact square_ninth_gap_bound_of_check hDen7 hwPos hGap hwz hz
      (eighth_gap_check_of_head_catalogs hb hc hLegacy hCat huHi hwHi hwOrder)
  · let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    let U6 : List ℕ := [p,q,r,s,t,u]
    let U7 : List ℕ := U6 ++ [v]
    have hU7Order : U7.Pairwise (· < ·) :=
      hOrder.sublist (List.sublist_append_left U7 [w,z])
    have hU6Order := (List.pairwise_append.mp hU7Order).1
    have hU6U7 : U6.toFinset ⊆ U7.toFinset := by
      rw [List.toFinset_append]
      exact Finset.subset_union_left
    have hA7 : U7.toFinset ⊆ P \ C := by
      intro a ha
      exact hOuter a (List.mem_append_left [w,z] (List.mem_toFinset.mp ha))
    have hA6 := hU6U7.trans hA7
    have hpFloor := minimum_candidate_floor hb hc hCat.first
    have hpOrder : ∀ a ∈ [q,r,s,t,u,v,w,z], p < a := (List.pairwise_cons.mp hOrder).1
    have hFloor (a : ℕ) (ha : a ∈ U7.toFinset) : 41000000000000000000 ≤ a := by
      rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha
      · exact hpFloor
      · exact hpFloor.trans (hpOrder a (List.mem_append_left [w,z] ha)).le
    have hvOrder : v < w := (le_max_left _ _).trans_lt hCat.eighthLower
    have hvOuter := hOuter v (by simp)
    have hvNotU : v ∉ U6.toFinset := by
      intro hv
      exact (lt_irrefl v) ((List.pairwise_append.mp hU7Order).2.2 v (List.mem_toFinset.mp hv) v (by simp))
    have hv : v ∈ P \ (C ∪ U6.toFinset) := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hvOuter).1,
        fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hvOuter).2 hvNotU⟩
    have hUnion : C ∪ U7.toFinset = insert v (C ∪ U6.toFinset) := by
      change C ∪ (U6 ++ [v]).toFinset = _
      have hSingle : ([v] : List ℕ).toFinset = ({v} : Finset ℕ) := by simp
      rw [List.toFinset_append, hSingle]
      ext a
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    have hvMin (x : ℕ) (hx : x ∈ P \ (C ∪ U6.toFinset)) : v ≤ x := by
      by_cases hEq : x = v
      · exact hEq.ge
      · have hx' : x ∈ P \ (C ∪ U7.toFinset) := by
          rw [hUnion]
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h =>
            (Finset.mem_insert.mp h).elim hEq (Finset.mem_sdiff.mp hx).2⟩
        exact hvOrder.le.trans (hwMin x hx')
    have hvHi : v < 851 * 10 ^ 27 := (Finset.mem_filter.mp hCat.seventh).2.2.2.2.1
    have hMod6 := square_seventh_modulo_of_minimum hP E hNo11 hm4 he4 hb hc hCP hA6
      (fun a ha => hFloor a (hU6U7 ha)) hv hvMin hvHi
    have hMod7 := square_eighth_modulo_of_minimum hP E hNo11 hm4 he4 hb hc hCP hA7
      hFloor hw hwMin hwHi
    exact ninth_gap_of_modulo_head hb hc hModulo hCat huHi hwHi (hU6Order.imp ne_of_lt)
      (hU7Order.imp ne_of_lt) hMod6 hMod7 hwz hwOrder hGap hz

/-- The checked modular traversal supplies the ordered-window gap for a number. -/
theorem near_ordered_ninth_gap_of_modulo_profile {n b c : ℕ}
    (hCheck : thresholdProfileCheck b c = true) : NearOrderedNinthGap n b c :=
  near_ordered_ninth_gap_of_mixed_head_checks fun head hHead =>
    Or.inr (List.all_eq_true.mp hCheck head hHead)

end OMA.Erdos1052Z11NearModuloOrderedGap
