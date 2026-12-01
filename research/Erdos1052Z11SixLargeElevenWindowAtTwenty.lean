import Erdos1052Z11SixLargeMiddleElevenThreeNonseeds
import Erdos1052Z11ElevenHalf827Obstruction
import Erdos1052Z11SmallElevenDivisorsThrough1726

namespace OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11ElevenHalf827Obstruction (core45_eleven_half_ne_827)
open OMA.Erdos1052Z11SmallElevenDivisorsThrough1726
  (core45_eleven_half_ne_811 core45_eleven_half_ne_839 core45_eleven_half_ne_863)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- A half-index in the short prime-index sieve must survive its divisor checks. -/
theorem core45_six_large_at_twenty_eleven_mem_sieve {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → 838 ≤ e → e < 2764 → e / 2 ∈ elevenSurvivors := by
  intro P T G e hCount hG heLo heHi
  have htPrime : (e / 2).Prime := by
    rcases (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.1 with
      ht | ht | ht
    · exact ht.2
    · change e / 2 = 36481 at ht
      omega
    · change e / 2 = 37249 at ht
      omega
  rcases far_sixteen_eleven_half_index_survivors htPrime (by omega) (by omega) with ht | hSmall
  · exact ht
  · obtain ⟨d, hd, hdHi, hdDiv⟩ := hSmall
    change e % 4 = 2 at he4
    rw [show 2 * (e / 2) = e by omega] at hdDiv
    exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans (by decide +kernel))).2 hdDiv).elim

/-- At most twenty exteriors and exactly six large ones leave five eleven
exponents in the window from 1574 to 2122. -/
theorem core45_six_large_at_twenty_eleven_cases_1574_to_2122 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → 1574 ≤ e → e < 2122 →
      e = 1574 ∨ e = 1646 ∨ e = 1658 ∨ e = 1906 ∨ e = 1954 := by
  intro P T G e hCount hG heLo heHi
  have ht := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore
    hCount hG (by omega) (by omega)
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 787 ≤ t ∧ t < 1061) :=
    Finset.mem_filter.mpr ⟨ht, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 787 ≤ t ∧ t < 1061) =
    ({787, 811, 823, 827, 829, 839, 863, 953, 977} : Finset ℕ) by decide +kernel] at hWindow
  have h811 := core45_eleven_half_ne_811 h hS hm4 he4 hb hCore
  have h827 := core45_eleven_half_ne_827 h hS hm4 he4 hb hCore
  have h839 := core45_eleven_half_ne_839 h hS hm4 he4 hb hCore
  have h863 := core45_eleven_half_ne_863 h hS hm4 he4 hb hCore
  change e % 4 = 2 at he4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hWindow
  change e / 2 ≠ 811 at h811
  change e / 2 ≠ 827 at h827
  change e / 2 ≠ 839 at h839
  change e / 2 ≠ 863 at h863
  omega

#print axioms core45_six_large_at_twenty_eleven_mem_sieve
#print axioms core45_six_large_at_twenty_eleven_cases_1574_to_2122

end OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty
