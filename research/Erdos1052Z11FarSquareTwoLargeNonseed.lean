import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11BinaryIndexSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSquareTwoLargeNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd binary_weight_le_of_bound
  from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 3000

/-- In the prime-square binary case and short eleven cases, two nonseed
exterior primes exceed the supplied cutoff. -/
theorem core45_square_two_large_nonseed_at_cut {n b a L : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2)
    (hL : 10 ^ 39 ≤ L) (hLHi : L + 1 < 2 ^ 203) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 → (∀ p ∈ U, p < 10 ^ 39) →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N, L < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let V := T \ U
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let J := V.filter (fun r => L < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e)
  change T.card ≤ 16 → U ⊆ T → _ → _ → _
  intro hCount hU hUCard hUSmall
  by_cases hEnough : 2 ≤ J.card
  · obtain ⟨N, hN, hCard⟩ := Finset.exists_subset_card_eq hEnough
    exact ⟨N, hN.trans (Finset.filter_subset _ _), hCard, fun r hr => (Finset.mem_filter.mp (hN hr)).2⟩
  exfalso
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hmSquare : m = 2 * a ^ 2 := by
    change m / 2 = a ^ 2 at hSquare
    rw [← hSquare]
    omega
  have hmLow : 12530018 ≤ m := by
    rw [hmSquare]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left haLo 2)
  have hVCard : V.card ≤ 7 := by
    rw [show V = T \ U from rfl, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hPrefix : (∑ p ∈ U, w p) ≤ 1170 := by
    calc
      _ ≤ ∑ _p ∈ U, 130 :=
        Finset.sum_le_sum fun p hp => binary_weight_le_of_bound (hUSmall p hp) (by decide +kernel)
      _ = 1170 := by simp [hUCard]
  obtain ⟨r, hr, hWLo, hrB, hrF, _⟩ := nonseed_after_prefix_of_budget (L := 202)
    hP hBalance hm4 he4 hb hCoreP hU hVCard hPrefix (by omega) (by decide)
  change r ∈ V at hr
  have hrBig : L < r := lower_of_two_pow_dvd hLHi (two_pow_dvd_of_binary_weight hWLo)
  have hrJ : r ∈ J := Finset.mem_filter.mpr ⟨hr, hrBig, hrB, hrF⟩
  have hJOnly : J = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrJ)
      (by rw [Finset.card_singleton]; omega)).symm
  have hVPrime (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hVRest : (V.erase r).card ≤ 6 := by rw [Finset.card_erase_of_mem hr]; omega
  have hwOther (p : ℕ) (hp : p ∈ V.erase r) : w p ≤ 202 := by
    obtain ⟨hpNe, hpV⟩ := Finset.mem_erase.mp hp
    by_cases hpSmall : p ≤ L
    · exact binary_weight_le_of_bound (Nat.lt_succ_of_le hpSmall) hLHi
    have hpJ : p ∉ J := fun hJ => hpNe (Finset.mem_singleton.mp (hJOnly ▸ hJ))
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNo
      exact hpJ (Finset.mem_filter.mpr ⟨hpV, lt_of_not_ge hpSmall, hNo⟩)
    obtain ⟨hpPrime, hpTwo⟩ := hVPrime p hpV
    rcases hSeed with hpB | hpF
    · exact (binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpB).le.trans (by decide)
    · have hd : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hpF
      exact (binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hd).le.trans (by decide)
  have hTail : (∑ p ∈ V.erase r, w p) ≤ 1212 := by
    calc
      _ ≤ ∑ _p ∈ V.erase r, 202 := Finset.sum_le_sum hwOther
      _ = (V.erase r).card * 202 := by simp
      _ ≤ 1212 := Nat.mul_le_mul_right _ hVRest
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  rw [← Finset.sum_sdiff hU] at hVal
  change m = (∑ p ∈ V, w p) + (∑ p ∈ U, w p) + 379 at hVal
  rw [← Finset.sum_erase_add V w hr] at hVal
  have hrWeight : m - 2761 ≤ w r := by omega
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
  have hqT : q ∈ T := Finset.mem_sdiff.mpr
    ⟨hqP, fun hqC => hqBig.not_ge ((hCoreSmall b hb q hqC).le.trans hL)⟩
  have hqV : q ∈ V :=
    Finset.mem_sdiff.mpr ⟨hqT, fun hqU => (hUSmall q hqU).not_ge (hL.trans hqBig.le)⟩
  have hqJ : q ∉ J := fun hJ => (by omega : q ≠ r) (Finset.mem_singleton.mp (hJOnly ▸ hJ))
  have hqSeed : q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e := by
    by_contra! hNo
    exact hqJ (Finset.mem_filter.mpr ⟨hqV, hqBig, hNo⟩)
  have hqPow : 2 ^ (m - 2761) ≤ q := (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hqGt
  have hqNoF : ¬ q ∣ 1 + 11 ^ e := by
    intro hDvd
    have hUpper : 1 + 11 ^ e ≤ (2 : ℕ) ^ 1351 := by
      change e = 382 ∨ e = 386 at heSmall
      rcases heSmall with he | he <;> rw [he] <;> decide +kernel
    have hLower : (2 : ℕ) ^ 1351 < 2 ^ (m - 2761) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hqCap := Nat.le_of_dvd (by positivity : 0 < 1 + 11 ^ e) hDvd
    exact (hLower.trans_le hqPow).not_ge (hqCap.trans hUpper)
  have hqB : q ∣ 2 ^ m + 1 := hqSeed.resolve_right hqNoF
  have haOdd : Odd a := ha.odd_of_ne_two (by omega)
  have haDiv : a ∣ m := by
    refine ⟨2 * a, ?_⟩
    rw [hmSquare, pow_two]
    ac_rfl
  let d := 2 ^ (2 * a) + 1
  have hdDiv : d ∣ 2 ^ m + 1 := binary_seed_dvd_of_odd_index hm4 haOdd haDiv
  have hdBig : (2 : ℕ) ^ 2762 ≤ d :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2762 ≤ 2 * a)).trans (Nat.le_succ _)
  have haSqLo : 2 * a ≤ a ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right a (by omega)
  have hGap : 2 * a + 1 ≤ m - 2761 := by omega
  have hdSmall : d < 2 ^ (m - 2761) := by
    have hdLt : d < 2 ^ (2 * a + 1) := by
      have hPos : 1 < (2 : ℕ) ^ (2 * a) := by
        simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega : 0 < 2 * a)
      dsimp only [d]
      rw [pow_succ]
      omega
    exact hdLt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hGap)
  have hCoprime : q.Coprime d := (hP q hqP).1.coprime_iff_not_dvd.mpr fun hDvd =>
    (hdSmall.trans_le hqPow).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hDvd)
  have hProd := hCoprime.mul_dvd_of_dvd_of_dvd hqB hdDiv
  have hCompare : (2 : ℕ) ^ (m + 1) ≤ q * d := by
    calc
      _ = 2 ^ (m - 2761) * 2 ^ 2762 := by rw [← pow_add, show m - 2761 + 2762 = m + 1 by omega]
      _ ≤ _ := Nat.mul_le_mul hqPow hdBig
  have hSeedLt : (2 : ℕ) ^ m + 1 < 2 ^ (m + 1) := by
    have hPos : 1 < (2 : ℕ) ^ m := by
      simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega : 0 < m)
    rw [pow_succ]
    omega
  exact (hSeedLt.trans_le hCompare).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hProd)

/-- In the prime-square binary case and short eleven cases, two large
outside primes must carry binary weight without dividing either seed. -/
theorem core45_square_two_large_nonseed {n b a : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 180000000000000000000000000000) →
    ∃ N ⊆ T \ U, N.card = 2 ∧ ∀ r ∈ N, 10 ^ 39 < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  dsimp only
  intro hCount hU hUCard hUSmall
  exact core45_square_two_large_nonseed_at_cut h hS hm4 he4 hb hCore heSmall ha haLo hSquare
    le_rfl (by decide +kernel) hCount hU hUCard
    (fun p hp => (hUSmall p hp).trans_le (by decide +kernel))

end OMA.Erdos1052Z11FarSquareTwoLargeNonseed
