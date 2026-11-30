import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoNonseedsOfRelative

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd binary_weight_le_of_bound
  from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1000

/-- Under the relative seed bound, two large primes outside the ten-prime
prefix divide neither seed. -/
theorem core45_near_two_nonseeds_of_relative {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hRel : 1 + 11 ^ n.factorization 11 < 2 ^ (padicValNat 2 n / 2 - 735)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 10 →
      (∀ p ∈ U, p < 10 ^ 39) → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 843 →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N,
      (10 : ℕ) ^ 72 < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let V := T \ U
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 72
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let J := V.filter (fun r => L < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e)
  change T.card ≤ 16 → U ⊆ T → _ → _ → _ → _
  intro hCount hU hUCard hUSmall hUWeight
  by_cases hEnough : 2 ≤ J.card
  · obtain ⟨N, hN, hCard⟩ := Finset.exists_subset_card_eq hEnough
    exact ⟨N, hN.trans (Finset.filter_subset _ _), hCard,
      fun r hr => (Finset.mem_filter.mp (hN hr)).2⟩
  exfalso
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hVCard : V.card ≤ 6 := by
    rw [show V = T \ U from rfl, Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 10
  have hBudget : 379 + 843 + 6 * 630 < m :=
    (by decide : 379 + 843 + 6 * 630 < 5006).trans_le hmLo
  obtain ⟨r, hr, hrLo, hrBinary, hrEleven, _⟩ :=
    nonseed_after_prefix_of_budget hP E hm4 he4 hb hCP hU hVCard hUWeight hBudget
      (by decide : 1 ≤ 630)
  change r ∈ V at hr
  have hrBig : L < r := lower_of_two_pow_dvd (k := 631) (by decide +kernel)
    (two_pow_dvd_of_binary_weight hrLo)
  have hrJ : r ∈ J := Finset.mem_filter.mpr ⟨hr, hrBig, hrBinary, hrEleven⟩
  have hJOnly : J = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrJ)
      (by rw [Finset.card_singleton]; omega)).symm
  have hVPrime (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hOtherCard : (V.erase r).card ≤ 5 := by
    rw [Finset.card_erase_of_mem hr]
    omega
  have hwOther (p : ℕ) (hp : p ∈ V.erase r) : w p ≤ 240 := by
    obtain ⟨hpNe, hpV⟩ := Finset.mem_erase.mp hp
    by_cases hpSmall : p ≤ L
    · exact binary_weight_le_of_bound (Nat.lt_succ_of_le hpSmall) (by decide +kernel)
    have hpJ : p ∉ J := fun hJ => hpNe (Finset.mem_singleton.mp (hJOnly ▸ hJ))
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNo
      exact hpJ (Finset.mem_filter.mpr ⟨hpV, lt_of_not_ge hpSmall, hNo⟩)
    obtain ⟨hpPrime, hpTwo⟩ := hVPrime p hpV
    rcases hSeed with hpB | hpF
    · exact (binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpB).le.trans (by decide)
    · have hd : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hpF
      exact (binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hd).le.trans (by decide)
  have hOtherSum : (∑ p ∈ V.erase r, w p) ≤ 5 * 240 := calc
    _ ≤ ∑ _p ∈ V.erase r, 240 := Finset.sum_le_sum hwOther
    _ = (V.erase r).card * 240 := by simp
    _ ≤ 5 * 240 := Nat.mul_le_mul_right _ hOtherCard
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff hU] at hVal
  change m = (∑ p ∈ V, w p) + (∑ p ∈ U, w p) + 379 at hVal
  rw [← Finset.sum_erase_add V w hr] at hVal
  change (∑ p ∈ U, w p) ≤ 843 at hUWeight
  have hrWeight : m - 2422 ≤ w r := by omega
  have hrPow := two_pow_dvd_of_binary_weight hrWeight
  have hrDiv : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p)
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1).mul_left _
  obtain ⟨hrPrime, hrTwo⟩ := hVPrime r hr
  have hrSuccessors := (hrPrime.dvd_mul.mp hrDiv).resolve_left
    (fun hSeed => (hrPrime.dvd_mul.mp hSeed).elim hrBinary hrEleven)
  obtain ⟨q, hqP, hqDvd⟩ := (hrPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSuccessors
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hqTwice := two_mul_le hrPrime hrTwo hqPrime hqTwo hqDvd
  have hqGt : r + 1 ≤ q := by have hrLo := hrPrime.two_le; omega
  have hqBig : L < q := hrBig.trans (Nat.lt_of_succ_le hqGt)
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 39 := by
    decide +kernel
  have hSize : (10 : ℕ) ^ 39 ≤ L := by decide +kernel
  have hqT : q ∈ T :=
    Finset.mem_sdiff.mpr ⟨hqP, fun hqC => hqBig.not_ge ((hCoreSmall b hb q hqC).le.trans hSize)⟩
  have hqV : q ∈ V :=
    Finset.mem_sdiff.mpr ⟨hqT, fun hqU => hqBig.not_ge ((hUSmall q hqU).le.trans hSize)⟩
  have hqJ : q ∉ J := fun hJ => (by omega : q ≠ r) (Finset.mem_singleton.mp (hJOnly ▸ hJ))
  have hqSeed : q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e := by
    by_contra! hNo
    exact hqJ (Finset.mem_filter.mpr ⟨hqV, hqBig, hNo⟩)
  have hqPow : (2 : ℕ) ^ (m - 2422) ≤ q := (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hqGt
  have hqBeyondBinary : (2 : ℕ) ^ (m / 2 + 1) < q :=
    (Nat.pow_lt_pow_right (by decide) (by omega : m / 2 + 1 < m - 2422)).trans_le hqPow
  rcases hqSeed with hqBinary | hqEleven
  · obtain ⟨A, B, hFact, hALo, hBLo, hAHi, hBHi, _, _⟩ :=
      binary_seed_two_factor_bounds_with_mod hm4 (show 6 ≤ m by omega)
    have hAPos : 0 < A := (Nat.pow_pos Nat.zero_lt_two).trans_le hALo
    have hBPos : 0 < B := (Nat.pow_pos Nat.zero_lt_two).trans_le hBLo
    rw [hFact] at hqBinary
    rcases hqPrime.dvd_mul.mp hqBinary with hqA | hqB
    · exact hqBeyondBinary.not_ge ((Nat.le_of_dvd hAPos hqA).trans hAHi)
    · exact hqBeyondBinary.not_ge ((Nat.le_of_dvd hBPos hqB).trans hBHi)
  · have hElevenLt : 1 + 11 ^ e < q :=
      (hRel.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : m / 2 - 735 ≤ m / 2 + 1))).trans
        hqBeyondBinary
    exact hElevenLt.not_ge (Nat.le_of_dvd (by positivity) hqEleven)

#print axioms core45_near_two_nonseeds_of_relative

end OMA.Erdos1052Z11NearTwoNonseedsOfRelative
