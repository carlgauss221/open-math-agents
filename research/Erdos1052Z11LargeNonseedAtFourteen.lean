import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11FarNineSmallExteriors
import Erdos1052Z11CloseSixSmallExteriors

namespace OMA.Erdos1052Z11LargeNonseedAtFourteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed core45_binary_budget_after_prefix)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11CloseSixSmallExteriors (close_six_small_exteriors)

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1300

private theorem two_pow_dvd_of_binary_weight {k p : ℕ} (h : k ≤ padicValNat 2 (p + 1)) :
    2 ^ k ∣ p + 1 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using h)

private theorem lower_of_two_pow_dvd {a k p : ℕ} (h : a + 1 < 2 ^ k) (hd : 2 ^ k ∣ p + 1) :
    a < p := Nat.lt_of_succ_lt_succ (h.trans_le (Nat.le_of_dvd (Nat.succ_pos p) hd))

private theorem binary_weight_le_of_bound {p L k : ℕ} (hLt : p < L)
    (hPow : L < 2 ^ (k + 1)) : padicValNat 2 (p + 1) ≤ k := by
  by_contra! hHigh
  have hd : 2 ^ (k + 1) ∣ p + 1 := two_pow_dvd_of_binary_weight hHigh
  exact hPow.not_ge ((Nat.le_of_dvd (Nat.succ_pos p) hd).trans (Nat.succ_le_of_lt hLt))

private theorem binary_prefix_budget {T : Finset ℕ} {d L k : ℕ}
    (h : ∃ U ⊆ T, U.card = d ∧ ∀ p ∈ U, p < L)
    (hSmall : L ≤ 10 ^ 39) (hPow : L < 2 ^ (k + 1)) :
    ∃ U ⊆ T, U.card = d ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ d * k := by
  obtain ⟨U, hU, hCard, hBound⟩ := h
  have hVal (p : ℕ) (hp : p ∈ U) := binary_weight_le_of_bound (hBound p hp) hPow
  refine ⟨U, hU, hCard, fun p hp => (hBound p hp).trans_le hSmall, ?_⟩
  calc
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ ∑ _p ∈ U, k := Finset.sum_le_sum hVal
    _ = d * k := by simp [hCard]

/-- A third large exterior prime carries binary valuation and divides neither seed.
Its successor gains a stronger power of two in the absence of a close prime. -/
theorem core45_large_nonseed_at_fourteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 14 → ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ q ∧ r ≠ p ∧ r ≠ q ∧
      p ∣ (2 ^ m + 1) / 5 ∧ q ∣ (1 + 11 ^ e) / 122 ∧ 10 ^ 52 < p ∧ 10 ^ 39 < q ∧
      ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e ∧ 2 ^ 691 ∣ r + 1 ∧ 10 ^ 208 < r ∧
      (¬ (m / 2).Prime → 2 ^ 2088193 ∣ r + 1) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        2 ^ 1251 ∣ r + 1 ∧ 10 ^ 376 < r ∧ (¬ (m / 2).Prime → 2 ^ 4176255 ∣ r + 1)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 14 → _
  intro hCount
  obtain ⟨hmLo, hmCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  have hmComp (hComp : ¬ (m / 2).Prime) : 12530018 ≤ m := hmCases.resolve_left hComp
  have hExists : ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ q ∧ r ≠ p ∧ r ≠ q ∧
      p ∣ (2 ^ m + 1) / 5 ∧ q ∣ (1 + 11 ^ e) / 122 ∧ 10 ^ 52 < p ∧ 10 ^ 39 < q ∧
      691 ≤ padicValNat 2 (r + 1) ∧ (¬ (m / 2).Prime → 2088193 ≤ padicValNat 2 (r + 1)) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → 1251 ≤ padicValNat 2 (r + 1) ∧
        (¬ (m / 2).Prime → 4176255 ≤ padicValNat 2 (r + 1))) := by
    by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hNear
      obtain ⟨U, hU, hCard, hcU, hSmall⟩ := close_six_small_exteriors h hS hm4 he4 hb hCore hc hcD
      have hcVal : padicValNat 2 (c + 1) = 30 :=
        (by decide +kernel : ∀ a ∈ closePrimes, padicValNat 2 (a + 1) = 30) c hc
      have hErase : (U.erase c).card = 5 := by
        have h := Finset.card_erase_add_one hcU
        omega
      have hRest : (∑ p ∈ U.erase c, padicValNat 2 (p + 1)) ≤ 5 * 90 := by
        calc
          (∑ p ∈ U.erase c, padicValNat 2 (p + 1)) ≤ ∑ _p ∈ U.erase c, 90 :=
            Finset.sum_le_sum fun p hp => binary_weight_le_of_bound
              (hSmall p (Finset.mem_of_mem_erase hp)) (by decide +kernel : 22 * 10 ^ 26 < 2 ^ (90 + 1))
          _ = 5 * 90 := by simp [hErase]
      have hPrefix : ∃ U ⊆ T, U.card = 6 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
          (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 480 := by
        refine ⟨U, hU, hCard, fun p hp => (hSmall p hp).trans_le (by decide), ?_⟩
        rw [← Finset.sum_erase_add U (fun p => padicValNat 2 (p + 1)) hcU, hcVal]
        omega
      obtain ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpL, hqL, hBound⟩ :=
        core45_binary_budget_after_prefix h hS hm4 he4 hb hCore he382
          (by exact (by decide : 381 + 480 < 5006).trans_le hmLo) hCount hPrefix
      change m ≤ 861 + 6 * padicValNat 2 (r + 1) at hBound
      refine ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpL, hqL, by omega, ?_, ?_⟩
      · intro hComp
        have hHigh := hmComp hComp
        omega
      · exact fun hAbsent => (hAbsent c hc hcD).elim
    · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hNear ⟨c, hc, hcD⟩
      have hPrefix := binary_prefix_budget (k := 97)
        (far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent) (by decide) (by decide +kernel)
      obtain ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpL, hqL, hBound⟩ :=
        core45_binary_budget_after_prefix h hS hm4 he4 hb hCore he382
          (by exact (by decide : 381 + 9 * 97 < 5006).trans_le hmLo) hCount hPrefix
      change m ≤ 1254 + 3 * padicValNat 2 (r + 1) at hBound
      have hMore (hComp : ¬ (m / 2).Prime) : 4176255 ≤ padicValNat 2 (r + 1) := by
        have hHigh := hmComp hComp
        omega
      exact ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpL, hqL, by omega,
        fun hComp => (by decide : 2088193 ≤ 4176255).trans (hMore hComp),
        fun _ => ⟨by omega, hMore⟩⟩
  obtain ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpL, hqL, hrW, hrComp, hrFar⟩ := hExists
  have hrInP : r ∈ P := (Finset.mem_sdiff.mp hr).1
  obtain ⟨hrOdd, hrFact⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hrInP).1
  have hrPrime : r.Prime := (Nat.mem_primeFactors.mp hrFact).1
  have hrNo (a j : ℕ) (hEven : j % 2 = 0) : ¬ r ∣ a ^ j + 1 := by
    intro hDiv
    have hOne := binary_weight_of_even_seed hrPrime hrOdd hEven hDiv
    omega
  have hrB : ¬ r ∣ 2 ^ m + 1 := hrNo 2 m (by omega)
  have hrF : ¬ r ∣ 1 + 11 ^ e := by
    simpa only [Nat.add_comm] using hrNo 11 e (by omega)
  have hrPow := two_pow_dvd_of_binary_weight hrW
  refine ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpL, hqL, hrB, hrF, hrPow,
    lower_of_two_pow_dvd (by decide +kernel) hrPow,
    fun hComp => two_pow_dvd_of_binary_weight (hrComp hComp), ?_⟩
  intro hAbsent
  obtain ⟨hFar, hFarComp⟩ := hrFar hAbsent
  have hFarPow := two_pow_dvd_of_binary_weight hFar
  exact ⟨hFarPow, lower_of_two_pow_dvd (by decide +kernel) hFarPow,
    fun hComp => two_pow_dvd_of_binary_weight (hFarComp hComp)⟩

end OMA.Erdos1052Z11LargeNonseedAtFourteen
