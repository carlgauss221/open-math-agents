import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11BinaryIndexSuccessor
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSquareNonseedWeights

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd from Erdos1052Z11LargeNonseedAtFourteen

set_option exponentiation.threshold 5200

private theorem two_pow_add_one_lt_next {j : ℕ} (hj : 0 < j) :
    (2 : ℕ) ^ j + 1 < 2 ^ (j + 1) := by
  have hPow : 1 < (2 : ℕ) ^ j := by
    simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hj
  rw [pow_succ]
  omega

/-- A prime above this bound is too large to divide the square binary seed. -/
theorem no_large_binary_supplier_of_square {m a k q : ℕ}
    (hm4 : m % 4 = 2) (haOdd : Odd a) (haLo : 2 ≤ a) (hmSquare : m = 2 * a ^ 2)
    (hk : k + 1 ≤ 2 * a) (hqPrime : q.Prime) (hqLarge : 2 ^ (m - k) ≤ q) :
    ¬ q ∣ 2 ^ m + 1 := by
  intro hqDvd
  have haDiv : a ∣ m := by
    refine ⟨2 * a, ?_⟩
    rw [hmSquare, pow_two]
    ac_rfl
  let d := (2 : ℕ) ^ (2 * a) + 1
  have hdDiv : d ∣ 2 ^ m + 1 := binary_seed_dvd_of_odd_index hm4 haOdd haDiv
  have hdBig : 2 ^ (k + 1) ≤ d :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hk).trans (Nat.le_succ _)
  have haSqLo : 2 * a ≤ a ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right a haLo
  have hGap : 2 * a + 1 ≤ m - k := by omega
  have hdSmall : d < 2 ^ (m - k) :=
    (two_pow_add_one_lt_next (by omega : 0 < 2 * a)).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two hGap)
  have hCoprime : q.Coprime d := hqPrime.coprime_iff_not_dvd.mpr fun hDvd =>
    (hdSmall.trans_le hqLarge).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hDvd)
  have hProd := hCoprime.mul_dvd_of_dvd_of_dvd hqDvd hdDiv
  have hCompare : (2 : ℕ) ^ (m + 1) ≤ q * d := by
    calc
      _ = 2 ^ (m - k) * 2 ^ (k + 1) :=
        by rw [← pow_add, show m - k + (k + 1) = m + 1 by omega]
      _ ≤ _ := Nat.mul_le_mul hqLarge hdBig
  exact ((two_pow_add_one_lt_next (by omega : 0 < m)).trans_le hCompare).not_ge
    (Nat.le_of_dvd (Nat.succ_pos _) hProd)

private theorem core45_short_eleven_nonseed_weights_of_supplier_bound {n b : ℕ} {U N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hmLo : 10000 ≤ padicValNat 2 n)
    (hNoLargeBinary : ∀ q : ℕ, q.Prime → 2 ^ (padicValNat 2 n - 4986) ≤ q →
      ¬ q ∣ 2 ^ (padicValNat 2 n) + 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 11 → (∀ p ∈ U, p < 5 * 10 ^ 59) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 → N ⊆ T \ U → N.card = 2 →
    (∀ r ∈ N, (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e)) →
    (∀ p ∈ (T \ U) \ N, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) →
    ∀ r ∈ N, 3600 < padicValNat 2 (r + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let V := T \ U
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 16 → U ⊆ T → U.card = 11 → (∀ p ∈ U, p < 5 * 10 ^ 59) →
    (∑ p ∈ U, w p) ≤ 1004 → N ⊆ V → N.card = 2 →
    (∀ r ∈ N, (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e)) →
    (∀ p ∈ V \ N, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) → ∀ r ∈ N, 3600 < w r
  intro hCount hU hUCard hUSmall hUSum hN hNCard hNNoSeed hRestSeed r hr
  by_contra! hrSmall
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change 10000 ≤ m at hmLo
  have hVCard : V.card ≤ 5 := by
    rw [show V = T \ U from rfl, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hRestCard : (V \ N).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hN, hNCard]
    omega
  have hVP (p : ℕ) (hp : p ∈ V) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hRestWeight (p : ℕ) (hp : p ∈ V \ N) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hVP p (Finset.mem_sdiff.mp hp).1)
    rcases hRestSeed p hp with hpBinary | hpEleven
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
    · have hDvd : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hpEleven
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hDvd
  have hRestSum : (∑ p ∈ V \ N, w p) ≤ 3 := by
    simpa only [Finset.sum_congr rfl hRestWeight, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      using hRestCard
  have hNEraseCard : (N.erase r).card = 1 := by
    rw [Finset.card_erase_of_mem hr, hNCard]
  obtain ⟨s, hsErase⟩ := Finset.card_eq_one.mp hNEraseCard
  have hs : s ∈ N := Finset.mem_of_mem_erase (hsErase.symm ▸ Finset.mem_singleton_self s)
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  rw [← Finset.sum_sdiff hU] at hVal
  change m = (∑ p ∈ V, w p) + (∑ p ∈ U, w p) + 379 at hVal
  rw [← Finset.sum_sdiff hN, ← Finset.sum_erase_add N w hr, hsErase, Finset.sum_singleton] at hVal
  have hsWeight : m - 4986 ≤ w s := by omega
  obtain ⟨x, hx, hxMax⟩ := N.exists_max_image id ⟨r, hr⟩
  have hxP : x ∈ P := hVP x (hN hx)
  obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
  obtain ⟨hxB, hxF⟩ := hNNoSeed x hx
  have hxDiv : x ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [hBalance]
    exact (Finset.dvd_prod_of_mem (fun p => p) hxP).mul_left _
  have hxSuccessors := (hxPrime.dvd_mul.mp hxDiv).resolve_left
    (fun hDvd => (hxPrime.dvd_mul.mp hDvd).elim hxB hxF)
  obtain ⟨q, hqP, hqDvd⟩ := (hxPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hxSuccessors
  have hqTwice := two_mul_le hxPrime hxTwo (hP q hqP).1 (hP q hqP).2 hqDvd
  have hqGt : x + 1 ≤ q := by have hxLo := hxPrime.two_le; omega
  have hqPow : (2 : ℕ) ^ (m - 4986) ≤ q :=
    (Nat.le_of_dvd (Nat.succ_pos s) (two_pow_dvd_of_binary_weight hsWeight)).trans
      ((Nat.add_le_add_right (hxMax s hs) 1).trans hqGt)
  have hqBig : 5 * 10 ^ 59 < q := calc
    _ < (2 : ℕ) ^ 203 := by decide +kernel
    _ ≤ 2 ^ (m - 4986) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ ≤ q := hqPow
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 5 * 10 ^ 59 := by
    decide +kernel
  have hqT : q ∈ T := Finset.mem_sdiff.mpr
    ⟨hqP, fun hqC => (hCoreSmall b hb q hqC).not_ge hqBig.le⟩
  have hqV : q ∈ V := Finset.mem_sdiff.mpr ⟨hqT, fun hqU => (hUSmall q hqU).not_ge hqBig.le⟩
  have hqOut : q ∉ N := fun hqN => (Nat.lt_of_succ_le hqGt).not_ge (hxMax q hqN)
  have hqNoEleven : ¬ q ∣ 1 + 11 ^ e := by
    intro hDvd
    have hUpper : 1 + 11 ^ e ≤ (2 : ℕ) ^ 1351 := by
      change e = 382 ∨ e = 386 at heSmall
      rcases heSmall with he | he <;> rw [he] <;> decide +kernel
    have hLower : (2 : ℕ) ^ 1351 < 2 ^ (m - 4986) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact (hLower.trans_le hqPow).not_ge ((Nat.le_of_dvd (by positivity) hDvd).trans hUpper)
  have hqNoBinary : ¬ q ∣ 2 ^ m + 1 := hNoLargeBinary q (hP q hqP).1 hqPow
  exact (hRestSeed q (Finset.mem_sdiff.mpr ⟨hqV, hqOut⟩)).elim hqNoBinary hqNoEleven

/-- Both nonseed exteriors after the eleven-prime prefix carry large binary weight. -/
theorem core45_square_nonseed_weights {n b a : ℕ} {U N : Finset ℕ}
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
    T.card ≤ 16 → U ⊆ T → U.card = 11 → (∀ p ∈ U, p < 5 * 10 ^ 59) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 → N ⊆ T \ U → N.card = 2 →
    (∀ r ∈ N, (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e)) →
    (∀ p ∈ (T \ U) \ N, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) →
    ∀ r ∈ N, 3600 < padicValNat 2 (r + 1) := by
  have hmSquare : padicValNat 2 n = 2 * a ^ 2 := by
    rw [← hSquare]
    omega
  have hmLower : 12530018 ≤ padicValNat 2 n := by
    rw [hmSquare]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left haLo 2)
  refine core45_short_eleven_nonseed_weights_of_supplier_bound
    h hS hm4 he4 hb hCore heSmall (by omega) ?_
  intro q hqPrime hqPow
  exact no_large_binary_supplier_of_square hm4 (ha.odd_of_ne_two (by omega))
    (by omega) hmSquare (by omega) hqPrime hqPow

/-- Both nonseed exteriors after the eleven-prime prefix carry large binary weight
when the binary exponent is at least 10000 and the eleven exponent is short. -/
theorem core45_short_eleven_nonseed_weights_of_m_ge_10000 {n b : ℕ} {U N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hmLo : 10000 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 11 → (∀ p ∈ U, p < 5 * 10 ^ 59) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 → N ⊆ T \ U → N.card = 2 →
    (∀ r ∈ N, (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e)) →
    (∀ p ∈ (T \ U) \ N, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) →
    ∀ r ∈ N, 3600 < padicValNat 2 (r + 1) := by
  refine core45_short_eleven_nonseed_weights_of_supplier_bound
    h hS hm4 he4 hb hCore heSmall hmLo ?_
  intro q hqPrime hqPow hqDvd
  let m := padicValNat 2 n
  change 10000 ≤ m at hmLo
  change (2 : ℕ) ^ (m - 4986) ≤ q at hqPow
  change q ∣ 2 ^ m + 1 at hqDvd
  have hqAbove : (2 : ℕ) ^ (m / 2 + 1) < q :=
    (Nat.pow_lt_pow_right (by decide) (by omega)).trans_le hqPow
  obtain ⟨A, B, hAB, hALo, hBLo, hAHi, hBHi⟩ :=
    binary_seed_two_factor_bounds hm4 (by omega : 6 ≤ m)
  rcases hqPrime.dvd_mul.mp (hAB ▸ hqDvd) with hqA | hqB
  · exact hqAbove.not_ge
      ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hALo) hqA).trans hAHi)
  · exact hqAbove.not_ge
      ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hBLo) hqB).trans hBHi)

theorem large_of_weight_above_3600 {r : ℕ} (h : 3600 < padicValNat 2 (r + 1)) :
    10 ^ 1080 < r :=
  lower_of_two_pow_dvd (by decide +kernel : (10 : ℕ) ^ 1080 + 1 < 2 ^ 3601)
    (two_pow_dvd_of_binary_weight h)

end OMA.Erdos1052Z11FarSquareNonseedWeights
