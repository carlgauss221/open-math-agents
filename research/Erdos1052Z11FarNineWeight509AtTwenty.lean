import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarFirstSixFloorsAt264
import Erdos1052Z11FarThreeMinimaAbundance

namespace OMA.Erdos1052Z11FarNineWeight509AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_ordered_nine_small_prefix)
open OMA.Erdos1052Z11FarFirstSixFloorsAt264 (far_first_six_floors_at_264)
open OMA.Erdos1052Z11FarThreeMinimaAbundance (core45_far_three_minima_abundance_false)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- With six large exteriors, the first six small exteriors have binary
successor weight at most 263. The last three of the prefix add at most 246. -/
theorem core45_far_nine_small_prefix_weight_le_509_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 20 → G.card = 6 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 509 ∧ ∀ p ∈ U, p ∈ farNinePrimeList := by
  intro P T G S hCount hG
  obtain ⟨U, hUS, hCard, _, hCatalog, p, q, r, s, t, u, v, w, y, hUEq, hPair,
    hrList, hsList, htList, huList, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    huHi, hLate, hRest⟩ := core45_far_ordered_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  let xs : List ℕ := [p, q, r, s, t, u, v, w, y]
  change U = xs.toFinset at hUEq
  have hFirstSix : padicValNat 2 (p + 1) + padicValNat 2 (q + 1) +
      padicValNat 2 (r + 1) + padicValNat 2 (s + 1) + padicValNat 2 (t + 1) +
        padicValNat 2 (u + 1) ≤ 263 := by
    by_contra! hSix
    obtain ⟨hp0, hq0, hr0⟩ := far_first_six_floors_at_264
      hb hPair hrList hsList htList huList hpq hqr hrs hst htu huHi hSix
    have hpS : p ∈ S := hUS (by rw [hUEq]; simp [xs])
    have hqS : q ∈ S := hUS (by rw [hUEq]; simp [xs])
    exact core45_far_three_minima_abundance_false
      h hS hm4 he4 hb hCore hCount hG hpS hqS hpq hp0 hq0 hr0 hRest
  have hOrdered : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  refine ⟨U, hUS, hCard, ?_, hCatalog⟩
  rw [hUEq, List.sum_toFinset _ (hOrdered.imp ne_of_lt)]
  simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

#print axioms core45_far_nine_small_prefix_weight_le_509_at_twenty

end OMA.Erdos1052Z11FarNineWeight509AtTwenty
