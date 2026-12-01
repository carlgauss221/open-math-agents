import Erdos1052Z11ShortElevenPairObstruction
import Erdos1052Z11Core45ElevenSuccessorAt1138
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSuccessorPairAt1138

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenSuccessorAt1138 (eleven_successor_weight_impossible_1138)
open OMA.Erdos1052Z11Core45ElevenSuccessorAt1138 (core45_eleven_cofactor_at_1138)
open private two_successor_factors_excluded from Erdos1052Z11ShortElevenPairObstruction

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4500

/-- Two direct successor factors at exponent 1138 have combined binary
weight below 2947 when there is another factor of the normalized seed. -/
theorem eleven_seed_pair_impossible_1138 {d y p q u v : ℕ}
    (hWeight : 2947 ≤ u + v) (hd : (2 : ℕ) ^ 64 ≤ d) (hy : 1 ≤ y)
    (hSeed : d * y = (1 + 11 ^ 1138) / 122) (hPair : p * q ∣ y + 1)
    (hpWeight : (2 : ℕ) ^ u ∣ p + 1) (hqWeight : (2 : ℕ) ^ v ∣ q + 1) : False := by
  have hpDiv : p ∣ y + 1 := (Nat.dvd_mul_right p q).trans hPair
  have hqDiv : q ∣ y + 1 := (Nat.dvd_mul_left q p).trans hPair
  have hu : u < 1961 := by
    by_contra! hLarge
    exact eleven_successor_weight_impossible_1138 hd hy hSeed hpDiv
      ((pow_dvd_pow 2 hLarge).trans hpWeight)
  have hv : v < 1961 := by
    by_contra! hLarge
    exact eleven_successor_weight_impossible_1138 hd hy hSeed hqDiv
      ((pow_dvd_pow 2 hLarge).trans hqWeight)
  let Y : ℕ := (1 + 11 ^ 1138) / 122
  obtain ⟨hYPos, hYCap, hResidue⟩ :
      0 < Y ∧ 8 * Y ≤ 2 ^ 3933 ∧ 2 ^ 986 < Y % 2 ^ 987 := by
    decide +kernel
  have hScale : 8 * Y ≤ 2 ^ (986 + (u + v)) :=
    hYCap.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  exact two_successor_factors_excluded (by decide : 1 ≤ 987)
    (by omega : 987 ≤ u) (by omega : 987 ≤ v)
    hYPos hScale hResidue hSeed hPair hpWeight hqWeight

/-- With a unique large eleven factor at exponent 1138, two distinct
prime divisors of its successor have combined binary weight below 2947. -/
theorem core45_eleven_two_direct_successors_weight_lt_2947_at_1138 {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 1138) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    E.card = 1 → ∀ y ∈ E, p.Prime → q.Prime → p ≠ q → p ∣ y + 1 → q ∣ y + 1 →
      padicValNat 2 (p + 1) + padicValNat 2 (q + 1) < 2947 := by
  intro P T G Y E hE y hyE hp hq hpq hpDiv hqDiv
  obtain ⟨d, hd, hdY, _⟩ := core45_eleven_cofactor_at_1138 h hS hm4 he4 hb hCore he hE y hyE
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hy : 1 ≤ y := (by decide : (1 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  change d * y = (1 + 11 ^ n.factorization 11) / 122 at hdY
  rw [he] at hdY
  have hPair := Nat.Prime.dvd_mul_of_dvd_ne hpq hp hq hpDiv hqDiv
  by_contra! hLarge
  exact eleven_seed_pair_impossible_1138 hLarge hd hy hdY hPair
    pow_padicValNat_dvd pow_padicValNat_dvd

#print axioms eleven_seed_pair_impossible_1138
#print axioms core45_eleven_two_direct_successors_weight_lt_2947_at_1138

end OMA.Erdos1052Z11ElevenSuccessorPairAt1138
