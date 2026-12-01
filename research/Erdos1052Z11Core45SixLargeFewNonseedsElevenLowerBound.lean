import Erdos1052Z11Core45SixLargeAtTwentyElevenLowerBound
import Erdos1052Z11Core45SixLargeSmallElevenHeavyLink
import Erdos1052Z11LowElevenSuccessorWeight

namespace OMA.Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyElevenLowerBound (core45_six_large_at_twenty_eleven_ge_838)
open OMA.Erdos1052Z11Core45SixLargeSmallElevenHeavyLink (core45_six_large_eleven_exponent_or_heavy_link)
open OMA.Erdos1052Z11LowElevenSuccessorWeight (eleven_successor_weight_impossible_below_1198)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

/-- At the six-large frontier, an eleven successor link to a binary
weight of at least 2069 forces the exponent to be at least 1198. -/
theorem core45_six_large_eleven_ge_1198_of_heavy_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 →
      (∃ y ∈ E, ∃ r : ℕ, r ∣ y + 1 ∧ 2069 ≤ padicValNat 2 (r + 1)) → 1198 ≤ e := by
  intro P T G e E hCount hG hLink
  by_contra! heHi
  obtain ⟨y, hyE, r, hrDiv, hrW⟩ := hLink
  have heLo : 838 ≤ e := core45_six_large_at_twenty_eleven_ge_838 h hS hm4 he4 hb hCore hCount hG
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hyPos : 1 ≤ y := (by decide : (1 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  change e % 4 = 2 at he4
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hyE).2.trans (Nat.div_dvd_of_dvd h122)
  have hSeed : d * y = 1 + 11 ^ e := by rw [hd, Nat.mul_comm]
  have hrPower : (2 : ℕ) ^ 2069 ∣ r + 1 := (pow_dvd_pow 2 hrW).trans pow_padicValNat_dvd
  exact eleven_successor_weight_impossible_below_1198 heLo heHi he4 hyPos hSeed hrDiv hrPower

/-- With at most two large nonseeds, the eleven exponent is at least 1138
in both 45-prime cores. -/
theorem core45_six_large_eleven_ge_1138_of_few_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card ≤ 2 → 1138 ≤ e := by
  intro P T G m e N hCount hG hN
  rcases core45_six_large_eleven_exponent_or_heavy_link h hS hm4 he4 hb hCore hCount hG hN with
    heHi | ⟨y, hyE, r, _, hrDvd, hrW⟩
  · exact heHi
  · exact (by decide : 1138 ≤ 1198).trans
      (core45_six_large_eleven_ge_1198_of_heavy_link h hS hm4 he4 hb hCore hCount hG
        ⟨y, hyE, r, hrDvd, hrW⟩)

#print axioms core45_six_large_eleven_ge_1198_of_heavy_link
#print axioms core45_six_large_eleven_ge_1138_of_few_nonseeds

end OMA.Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound
