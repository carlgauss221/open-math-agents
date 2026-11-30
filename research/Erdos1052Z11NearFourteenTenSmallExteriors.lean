import Erdos1052Z11NearFourteenNinthCut
import Erdos1052Z11NearTenPrefixBudget

namespace OMA.Erdos1052Z11NearFourteenTenSmallExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenNinthCut (near_fourteen_ninth_cut)
open OMA.Erdos1052Z11NearTenPrefixBudget (near_ten_prefix_budget)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourteenTailCap (near_fourteen_tail_cap)

/-- Adjoining the close prime to a distinct exterior prefix gives a distinct
list of primes outside the original core. -/
theorem near_prefix_in_original_exterior {b c : ℕ} {P : Finset ℕ} {xs : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hDistinct : xs.Nodup)
    (hOutside : ∀ x ∈ xs, x ∈ P \ insert c (coreWith2179742219647188991 b)) :
    (c :: xs).Nodup ∧ (c :: xs).toFinset ⊆ P \ coreWith2179742219647188991 b := by
  have hcNot : c ∉ coreWith2179742219647188991 b := (near_core_data hb hc).1
  have hcFresh : c ∉ xs := fun ha => (Finset.mem_sdiff.mp (hOutside c ha)).2
    (Finset.mem_insert_self c _)
  refine ⟨List.nodup_cons.mpr ⟨hcFresh, hDistinct⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha
  · exact Finset.mem_sdiff.mpr ⟨hcP, hcNot⟩
  · obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp (hOutside a ha)
    exact Finset.mem_sdiff.mpr ⟨haP, fun h => haOut (Finset.mem_insert_of_mem h)⟩

/-- The close prime and the first nine exterior minima give a ten-prime set
with a bounded product and bounded sum of successor valuations. -/
theorem near_fourteen_ten_small_exteriors {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 ∧ (∏ p ∈ U, p) ≤ 10 ^ 265 := by
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  change T.card ≤ 14 → _
  intro hCount
  have hCP : insert c C ⊆ P :=
    (near_fourteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount).1
  have hcP := hCP (Finset.mem_insert_self c C)
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,_,_,_,hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi⟩ :=
    near_fourteen_ninth_cut h hS hm4 he4 hb hCore hc hcD he382 hCount
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  obtain ⟨hDistinct, hU⟩ := near_prefix_in_original_exterior hb hc hcP
    (hOrder.imp ne_of_lt) hOuter
  exact ⟨U, hU, near_ten_prefix_budget hDistinct hc hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hzHi⟩

end OMA.Erdos1052Z11NearFourteenTenSmallExteriors
