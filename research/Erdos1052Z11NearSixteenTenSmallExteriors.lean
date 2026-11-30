import Erdos1052Z11NearSixteenNinthCut
import Erdos1052Z11NearSixteenTenPrefixBudget

namespace OMA.Erdos1052Z11NearSixteenTenSmallExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenNinthCut (near_sixteen_ninth_cut)
open OMA.Erdos1052Z11NearSixteenTenPrefixBudget (near_sixteen_ten_prefix_budget)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTailCap (near_sixteen_tail_cap)

/-- The close prime and the first nine exterior minima give a ten-prime set
with a bounded product and bounded sum of successor valuations. -/
theorem near_sixteen_ten_small_exteriors {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 843 ∧ (∏ p ∈ U, p) ≤ 10 ^ 266 := by
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  change T.card ≤ 16 → _
  intro hCount
  have hCP : insert c C ⊆ P :=
    (near_sixteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount).1
  have hcNot : c ∉ C := (near_core_data hb hc).1
  have hcT : c ∈ T := Finset.mem_sdiff.mpr ⟨hCP (Finset.mem_insert_self c C), hcNot⟩
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,_,_,_,hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,_,hzHi,_⟩ :=
    near_sixteen_ninth_cut h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hcFresh : c ∉ [p,q,r,s,t,u,v,w,z] := fun ha =>
    (Finset.mem_sdiff.mp (hOuter c ha)).2 (Finset.mem_insert_self c C)
  have hDistinct : ([c,p,q,r,s,t,u,v,w,z] : List ℕ).Nodup :=
    List.nodup_cons.mpr ⟨hcFresh, hOrder.imp ne_of_lt⟩
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  have hU : U ⊆ T := by
    intro a ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha
    · exact hcT
    · obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp (hOuter a ha)
      exact Finset.mem_sdiff.mpr ⟨haP, fun h => haOut (Finset.mem_insert_of_mem h)⟩
  exact ⟨U, hU, near_sixteen_ten_prefix_budget hDistinct hc hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hzHi⟩

end OMA.Erdos1052Z11NearSixteenTenSmallExteriors
