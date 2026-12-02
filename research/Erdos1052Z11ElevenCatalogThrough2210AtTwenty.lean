import Erdos1052Z11NearSixLargeElevenLowerBound1574
import Erdos1052Z11SixLargeElevenWindowAtTwenty
import Erdos1052Z11SmallElevenDivisorsBelow2362
import Erdos1052Z11CompositeSeedBlocksThrough1726
import Erdos1052Z11CompositeSeedBlocksThrough1954

namespace OMA.Erdos1052Z11ElevenCatalogThrough2210AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixLargeElevenLowerBound1574 (core45_six_large_eleven_ge_1574)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty
  (core45_six_large_at_twenty_eleven_cases_1574_to_2122
    core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11SmallElevenDivisorsBelow2362 (core45_eleven_half_ne_1061 core45_eleven_half_ne_1097)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726 (eleven_seed_composite_through_1726)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1954 (eleven_seed_composite_through_1954)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- At most twenty exteriors, exactly six large ones, and exponent at most 2210
leave five exponents in either 45-prime core. -/
theorem core45_eleven_mem_through_2210_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → n.factorization 11 ≤ 2210 →
      n.factorization 11 ∈ ([1574, 1646, 1658, 1906, 1954] : List ℕ) := by
  intro P T G hCount hG heHi
  let e := n.factorization 11
  change e % 4 = 2 at he4
  change e ≤ 2210 at heHi
  have heLo : 1574 ≤ e := core45_six_large_eleven_ge_1574 h hS hm4 he4 hb hCore hCount hG
  change e ∈ _
  by_cases hEarly : e < 2122
  · have hEarlyCases : e = 1574 ∨ e = 1646 ∨ e = 1658 ∨ e = 1906 ∨ e = 1954 :=
      core45_six_large_at_twenty_eleven_cases_1574_to_2122 h hS hm4 he4 hb hCore
        hCount hG heLo hEarly
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have ht : e / 2 ∈ elevenSurvivors := core45_six_large_at_twenty_eleven_mem_sieve
    h hS hm4 he4 hb hCore hCount hG (by omega) (by omega)
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1061 ≤ t ∧ t ≤ 1105) :=
    Finset.mem_filter.mpr ⟨ht, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 1061 ≤ t ∧ t ≤ 1105) =
    ({1061, 1097} : Finset ℕ) by decide +kernel] at hWindow
  have h1061 : e / 2 ≠ 1061 := core45_eleven_half_ne_1061 h hS hm4 he4 hb hCore
  have h1097 : e / 2 ≠ 1097 := core45_eleven_half_ne_1097 h hS hm4 he4 hb hCore
  rcases Finset.mem_insert.mp hWindow with ht1061 | ht1097
  · exact (h1061 ht1061).elim
  · exact (h1097 (Finset.mem_singleton.mp ht1097)).elim

/-- The normalized eleven seed is composite at each retained exponent. -/
theorem eleven_seed_composite_at_catalog_exponent {e : ℕ}
    (he : e ∈ ([1574, 1646, 1658, 1906, 1954] : List ℕ)) :
    let Y := (1 + 11 ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  by_cases hFirst : e = 1574 ∨ e = 1646 ∨ e = 1658
  · exact eleven_seed_composite_through_1726 hFirst
  exact eleven_seed_composite_through_1954 (by omega)

#print axioms core45_eleven_mem_through_2210_at_twenty
#print axioms eleven_seed_composite_at_catalog_exponent

end OMA.Erdos1052Z11ElevenCatalogThrough2210AtTwenty
