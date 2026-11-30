import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearGroupedSeventhCut
import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearGroupedNinthCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenSmallPrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSeventhCut (near_grouped_seventh_cut_of_sixth)
open OMA.Erdos1052Z11NearGroupedEighthCut (near_grouped_eighth_cut_of_seventh)
open OMA.Erdos1052Z11NearGroupedNinthCut (near_grouped_ninth_cut_of_eighth)
open private close_mem_exterior near_five_mem_base_tail near_close_first_five_product_le
  from Erdos1052Z11NearSevenSmallExteriorProduct
open private append_exterior_membership from Erdos1052Z11NearGroupedEighthCut
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

/-- The close prime and the next nine exterior minima form a ten-prime
set below the small-prime cutoff, with product bounded by `10 ^ 271`. -/
theorem core45_near_ten_small_prefix {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∃ U ⊆ S, U.card = 10 ∧ (∏ x ∈ U, x) ≤ 10 ^ 271 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change ∃ U ⊆ S, U.card = 10 ∧ (∏ x ∈ U, x) ≤ 10 ^ 271
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin⟩ :=
    core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨v, hv, huv, hvHi, hvMin, _⟩ :=
    near_grouped_seventh_cut_of_sixth h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu huHi hpMin huMin
  obtain ⟨w, hw, hvw, hwHi, hwMin, _⟩ :=
    near_grouped_eighth_cut_of_seventh h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hv hpList hqList hrList hsList htList hpq hqr hrs hst htu huv
      huHi hvHi hpMin huMin hvMin
  obtain ⟨z, hz, hwz, hzHi, _, _⟩ :=
    near_grouped_ninth_cut_of_eighth h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hv hw hpList hqList hrList hsList htList hpq hqr hrs hst htu huv hvw
      huHi hvHi hwHi hpMin huMin hvMin hwMin
  let xs₅ : List ℕ := [p, q, r, s, t]
  let xsLate : List ℕ := [u, v, w, z]
  let U₆ := insert c xs₅.toFinset
  let U₄ := xsLate.toFinset
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hOuter₆ : ∀ x ∈ xs₅ ++ [u], x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hOuter₇ : ∀ x ∈ xs₅ ++ [u, v], x ∈ P \ D := append_exterior_membership hOuter₆ hv
  have hOuter₈ : ∀ x ∈ xs₅ ++ [u, v, w], x ∈ P \ D := append_exterior_membership hOuter₇ hw
  have hOuter : ∀ x ∈ xs₅ ++ xsLate, x ∈ P \ D := append_exterior_membership hOuter₈ hz
  have hOrder : (xs₅ ++ xsLate).Pairwise (· < ·) := by
    simp [xs₅, xsLate]
    omega
  have hParts := List.pairwise_append.mp hOrder
  have hDistinct₅ : xs₅.Nodup := hParts.1.imp ne_of_lt
  have hDistinctLate : xsLate.Nodup := hParts.2.1.imp ne_of_lt
  have hcOut : c ∉ xs₅.toFinset := fun hcIn =>
    (Finset.mem_sdiff.mp (hOuter₅ c (List.mem_toFinset.mp hcIn))).2 (Finset.mem_insert_self c C)
  have hDisjoint : Disjoint U₆ U₄ := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx₆ hx₄
    have hxLate : x ∈ xsLate := List.mem_toFinset.mp hx₄
    rcases Finset.mem_insert.mp hx₆ with hxC | hxEarly
    · subst x
      exact (Finset.mem_sdiff.mp (hOuter c (List.mem_append_right _ hxLate))).2
        (Finset.mem_insert_self c C)
    · exact (Nat.lt_irrefl x) (hParts.2.2 x (List.mem_toFinset.mp hxEarly) x hxLate)
  have hzSmall : z ≤ 10 ^ 45 := hzHi.le.trans (by decide +kernel)
  have hOrderToLast : ((xs₅ ++ [u, v, w]) ++ [z]).Pairwise (· < ·) := hOrder
  have hInS (x : ℕ) (hx : x ∈ xs₅ ++ xsLate) : x ∈ S := by
    refine Finset.mem_filter.mpr ⟨mem_base_tail (Finset.subset_insert c C) (hOuter x hx), ?_⟩
    change x ∈ (xs₅ ++ [u, v, w]) ++ [z] at hx
    rcases List.mem_append.mp hx with hxOld | hxLast
    · exact ((List.pairwise_append.mp hOrderToLast).2.2 x hxOld z (List.mem_singleton_self z)).le.trans hzSmall
    · obtain rfl := List.mem_singleton.mp hxLast
      exact hzSmall
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨close_mem_exterior h hb hc hcD,
    (close_prime_bounds hc).2.1.trans (by decide +kernel)⟩
  have hU₆S : U₆ ⊆ S := Finset.insert_subset hcS
    (fun x hx => hInS x (List.mem_append_left _ (List.mem_toFinset.mp hx)))
  have hU₄S : U₄ ⊆ S := fun x hx => hInS x (List.mem_append_right _ (List.mem_toFinset.mp hx))
  have hCard : (U₆ ∪ U₄).card = 10 := by
    rw [Finset.card_union_of_disjoint hDisjoint]
    change (insert c xs₅.toFinset).card + xsLate.toFinset.card = 10
    rw [Finset.card_insert_of_notMem hcOut, List.toFinset_card_of_nodup hDistinct₅,
      List.toFinset_card_of_nodup hDistinctLate]
    rfl
  have hEarlyProduct : (∏ x ∈ U₆, x) ≤ 5 * 10 ^ 142 :=
    near_close_first_five_product_le hb hc hpList hqList hrList hsList hDistinct₅ hcOut htHi
  have hLateProduct : (∏ x ∈ U₄, x) ≤
      10 ^ 29 * ((1191 * 10 ^ 27) * ((301 * 10 ^ 29) * (5 * 10 ^ 37 + 15))) := by
    change (∏ x ∈ xsLate.toFinset, x) ≤ _
    rw [List.prod_toFinset _ hDistinctLate]
    simp only [xsLate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul huHi.le (Nat.mul_le_mul hvHi.le (Nat.mul_le_mul hwHi.le hzHi.le))
  refine ⟨U₆ ∪ U₄, Finset.union_subset hU₆S hU₄S, hCard, ?_⟩
  rw [Finset.prod_union hDisjoint]
  exact (Nat.mul_le_mul hEarlyProduct hLateProduct).trans (by decide +kernel)

#print axioms core45_near_ten_small_prefix

end OMA.Erdos1052Z11NearTenSmallPrefix
