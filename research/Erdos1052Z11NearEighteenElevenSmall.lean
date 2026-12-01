import Erdos1052Z11NearEighteenTenSmall
import Erdos1052Z11NearElevenSmallOfGapAtEighteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighteenElevenSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_ten_small_with_gap)
open OMA.Erdos1052Z11NearElevenSmallOfGapAtEighteen (core45_near_extend_ten_prefix_at_eighteen)
open private W from Erdos1052Z11Without240283

/-- In a close-prime profile with at most eighteen exteriors, the ten-prime
prefix and the least remaining exterior form a bounded eleven-prime set. -/
theorem core45_near_eighteen_eleven_small {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 18 →
      ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 ∧ (∏ p ∈ U, p) ≤ 10 ^ 265 ∧
        (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) ∧
        ∃ x ∈ T \ U, x.Prime ∧ (∀ p ∈ T \ U, x ≤ p) ∧ x < 2 ^ 236 - 4 ∧
          let V := insert x U
          V ⊆ T ∧ V.card = 11 ∧ (∀ p ∈ V, p < 2 ^ 236 - 4) ∧
            (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 1075 ∧ (∏ p ∈ V, p) ≤ 12 * 10 ^ 335 := by
  intro P C T hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUVal, hUProd, hGap⟩ :=
    core45_near_eighteen_ten_small_with_gap h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨x, hx, hxMin, hxCut, hV⟩ :=
    core45_near_extend_ten_prefix_at_eighteen h hS hm4 he4 hb hCore
      hCount hU hUCard hUSmall hUVal hUProd hGap
  have hxT : x ∈ T := Finset.mem_sdiff.mp hx |>.1
  have hxP : x ∈ P := Finset.mem_sdiff.mp hxT |>.1
  have hxPrime : x.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hxP))
  exact ⟨U, hU, hUCard, hUSmall, hUVal, hUProd, hGap, x, hx, hxPrime, hxMin, hxCut, hV⟩

#print axioms core45_near_eighteen_eleven_small

end OMA.Erdos1052Z11NearEighteenElevenSmall
