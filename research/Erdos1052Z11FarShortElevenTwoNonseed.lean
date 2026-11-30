import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11SoleBinarySourceObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenTwoNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SoleBinarySourceObstruction
  (binary_seed_quotient_cannot_supply_large_successor_of_budget)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (core45_large_nonseed_of_nine_prefix)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd binary_weight_le_of_bound
  from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 2100

private theorem core45_two_nonseed_of_budget {n b : ℕ} {U : Finset ℕ}
    {L k B g : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hElevenBound : 1 + 11 ^ n.factorization 11 < 2 ^ (padicValNat 2 n - g))
    (hL : 10 ^ 39 ≤ L) (hk : 1 ≤ k) (hSmallPow : L + 1 < 2 ^ (k + 1))
    (hFirstPow : L + 1 < 2 ^ 537) (hPrefixBudget : B ≤ 873)
    (hTotal : 379 + B + 6 * k ≤ g) (hBudget : 2 * g + 3 ≤ 5006) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < L) → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ B →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N, L < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let V := T \ U
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let J := V.filter (fun r => L < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e)
  change T.card ≤ 16 → U ⊆ T → _ → _ → _ → _
  intro hCount hU hUCard hUSmall hUW
  by_cases hEnough : 2 ≤ J.card
  · obtain ⟨N, hN, hCard⟩ := Finset.exists_subset_card_eq hEnough
    exact ⟨N, hN.trans (Finset.filter_subset _ _), hCard, fun r hr => (Finset.mem_filter.mp (hN hr)).2⟩
  exfalso
  obtain ⟨r, hr, hWLo, hrB, hrF⟩ :=
    core45_large_nonseed_of_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard
      (hUW.trans hPrefixBudget)
  change r ∈ V at hr
  have hrBig : L < r := lower_of_two_pow_dvd hFirstPow (two_pow_dvd_of_binary_weight hWLo)
  have hrJ : r ∈ J := Finset.mem_filter.mpr ⟨hr, hrBig, hrB, hrF⟩
  have hJOnly : J = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrJ)
      (by rw [Finset.card_singleton]; omega)).symm
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hVPrime (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hVCard : V.card ≤ 7 := by
    rw [show V = T \ U from rfl, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hVRest : (V.erase r).card ≤ 6 := by rw [Finset.card_erase_of_mem hr]; omega
  have hwOther (p : ℕ) (hp : p ∈ V.erase r) : w p ≤ k := by
    obtain ⟨hpNe, hpV⟩ := Finset.mem_erase.mp hp
    by_cases hpSmall : p ≤ L
    · exact binary_weight_le_of_bound (Nat.lt_succ_of_le hpSmall) hSmallPow
    have hpJ : p ∉ J := fun hJ => hpNe (Finset.mem_singleton.mp (hJOnly ▸ hJ))
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNo
      exact hpJ (Finset.mem_filter.mpr ⟨hpV, lt_of_not_ge hpSmall, hNo⟩)
    obtain ⟨hpPrime, hpTwo⟩ := hVPrime p hpV
    rcases hSeed with hpB | hpF
    · exact (binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpB).le.trans hk
    · have hd : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hpF
      exact (binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hd).le.trans hk
  have hTail : (∑ p ∈ V.erase r, w p) ≤ 6 * k := by
    calc
      _ ≤ ∑ _p ∈ V.erase r, k := Finset.sum_le_sum hwOther
      _ = (V.erase r).card * k := by simp
      _ ≤ 6 * k := Nat.mul_le_mul_right _ hVRest
  have hPrefix : (∑ p ∈ U, w p) ≤ B := hUW
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  rw [← Finset.sum_sdiff hU] at hVal
  change m = (∑ p ∈ V, w p) + (∑ p ∈ U, w p) + 379 at hVal
  rw [← Finset.sum_erase_add V w hr] at hVal
  have hrWeight : m - g ≤ w r := by omega
  have hrPow := two_pow_dvd_of_binary_weight hrWeight
  have hrDiv : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [hBalance]
    exact (Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1).mul_left _
  have hrPrime := (hVPrime r hr).1
  have hrSuccessors := (hrPrime.dvd_mul.mp hrDiv).resolve_left
    (fun hSeed => (hrPrime.dvd_mul.mp hSeed).elim hrB hrF)
  obtain ⟨q, hqP, hqDvd⟩ := (hrPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSuccessors
  have hqTwice := two_mul_le hrPrime (hVPrime r hr).2 (hP q hqP).1 (hP q hqP).2 hqDvd
  have hqGt : r + 1 ≤ q := by have hrTwo := hrPrime.two_le; omega
  have hqBig : L < q := hrBig.trans_le (by omega)
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 39 := by
    decide +kernel
  have hqT : q ∈ T :=
    Finset.mem_sdiff.mpr ⟨hqP, fun hqC => hqBig.not_ge ((hCoreSmall b hb q hqC).le.trans hL)⟩
  have hqV : q ∈ V :=
    Finset.mem_sdiff.mpr ⟨hqT, fun hqU => (hUSmall q hqU).not_ge hqBig.le⟩
  have hqJ : q ∉ J := fun hJ => (by omega : q ≠ r) (Finset.mem_singleton.mp (hJOnly ▸ hJ))
  have hqSeed : q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e := by
    by_contra! hNo
    exact hqJ (Finset.mem_filter.mpr ⟨hqV, hqBig, hNo⟩)
  have hqPow : 2 ^ (m - g) ≤ q := (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hqGt
  have hmLow : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hqNoF : ¬ q ∣ 1 + 11 ^ e := by
    intro hDvd
    have hqCap := Nat.le_of_dvd (by positivity : 0 < 1 + 11 ^ e) hDvd
    exact (hElevenBound.trans_le hqPow).not_ge hqCap
  have hqB : q ∣ 2 ^ m + 1 := hqSeed.resolve_right hqNoF
  let d := (2 ^ m + 1) / q
  have hdMul : d * q = 2 ^ m + 1 :=
    (Nat.mul_comm _ _).trans (Nat.mul_div_cancel' hqB)
  have hdPos : 0 < d := Nat.pos_of_ne_zero fun hd => by
    rw [hd, Nat.zero_mul] at hdMul
    exact (Nat.succ_ne_zero _) hdMul.symm
  have hSeedLt : (2 : ℕ) ^ m + 1 < 2 ^ (m + 1) := by
    have hPos : 1 < (2 : ℕ) ^ m := by
      simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega : 0 < m)
    rw [pow_succ]
    omega
  have hdLt : d < (2 : ℕ) ^ (g + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := (2 : ℕ) ^ (m - g))
    calc
      _ ≤ d * q := Nat.mul_le_mul_left _ hqPow
      _ = 2 ^ m + 1 := hdMul
      _ < 2 ^ (m + 1) := hSeedLt
      _ = _ := by rw [← pow_add, show (g + 1) + (m - g) = m + 1 by omega]
  have hdUp : 1 + (2 : ℕ) ^ (g + 1) ≤ 2 ^ (g + 2) := by
    have hPowPos : 0 < (2 : ℕ) ^ (g + 1) := Nat.pow_pos Nat.zero_lt_two
    rw [show g + 2 = (g + 1) + 1 by omega, pow_succ (2 : ℕ) (g + 1)]
    omega
  have hdSmall : 1 + d < (2 : ℕ) ^ (g + 2) :=
    (Nat.add_lt_add_left hdLt 1).trans_le hdUp
  exact (binary_seed_quotient_cannot_supply_large_successor_of_budget (g := g)
    (hBudget.trans hmLow) hdPos hdSmall hdMul hrPrime.pos hrPow) hqDvd

private theorem short_eleven_lt_binary_of_budget {n g : ℕ}
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hmLow : 5006 ≤ padicValNat 2 n) (hBudget : 2 * g + 3 ≤ 5006) :
    1 + 11 ^ n.factorization 11 < 2 ^ (padicValNat 2 n - g) := by
  have hUpper : 1 + 11 ^ n.factorization 11 ≤ (2 : ℕ) ^ 1351 := by
    rcases heSmall with he | he <;> rw [he] <;> decide +kernel
  exact hUpper.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- At either short exponent of eleven, two exterior primes above the cutoff
divide neither seed. -/
theorem core45_short_eleven_two_large_nonseed {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 180000000000000000000000000000) →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N, 10 ^ 39 < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  dsimp only
  intro hCount hU hUCard hUSmall
  have hPrefix : (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 873 := by
    calc
      _ ≤ ∑ _p ∈ U, 97 :=
        Finset.sum_le_sum fun p hp => binary_weight_le_of_bound (hUSmall p hp) (by decide +kernel)
      _ = 873 := by simp [hUCard]
  exact core45_two_nonseed_of_budget (L := 10 ^ 39) (k := 130) (B := 873) (g := 2032)
    h hS hm4 he4 hb hCore
    (short_eleven_lt_binary_of_budget heSmall
      (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1 (by decide))
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hCount hU hUCard
    (fun p hp => (hUSmall p hp).trans_le (by decide)) hPrefix

/-- The smaller valuation total of the nine-prime prefix forces two exterior primes
above the larger cutoff to divide neither seed. -/
theorem core45_short_eleven_two_nonseed_above_two_e61 {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 180000000000000000000000000000) →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 708 →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N, 2 * 10 ^ 61 < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  dsimp only
  intro hCount hU hUCard hUSmall hUW
  exact core45_two_nonseed_of_budget (L := 2 * 10 ^ 61) (k := 204) (B := 708) (g := 2311)
    h hS hm4 he4 hb hCore
    (short_eleven_lt_binary_of_budget heSmall
      (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1 (by decide))
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hCount hU hUCard
    (fun p hp => (hUSmall p hp).trans_le (by decide)) hUW

/-- A sufficiently small eleven seed forces two large exterior primes after the
nine-prime prefix to divide neither seed. -/
theorem core45_two_nonseed_above_two_e61_of_eleven_lt_binary {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hRel : 1 + 11 ^ n.factorization 11 < 2 ^ (padicValNat 2 n / 2 - 700)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 180000000000000000000000000000) →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 873 →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N, 2 * 10 ^ 61 < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  dsimp only
  intro hCount hU hUCard hUSmall hUW
  have hmLow : 5006 ≤ padicValNat 2 n :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hElevenBound : 1 + 11 ^ n.factorization 11 < 2 ^ (padicValNat 2 n - 2476) :=
    hRel.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  exact core45_two_nonseed_of_budget (L := 2 * 10 ^ 61) (k := 204) (B := 873) (g := 2476)
    h hS hm4 he4 hb hCore hElevenBound (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) hCount hU hUCard
    (fun p hp => (hUSmall p hp).trans_le (by decide)) hUW

end OMA.Erdos1052Z11FarShortElevenTwoNonseed
