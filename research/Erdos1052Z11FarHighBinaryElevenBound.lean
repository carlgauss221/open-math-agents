import Erdos1052Z11FarHighBinaryProfiles
import Erdos1052Z11FarHighBinaryElevenBudget
import Erdos1052Z11FarThreeNonseedBinaryBound
import Erdos1052Z11FarSingleLargeElevenWeight
import Erdos1052Z11FarSmallSeedSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHighBinaryElevenBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinaryProfiles (core45_far_high_binary_counts_and_prime_halves)
open OMA.Erdos1052Z11FarHighBinaryElevenBudget (core45_far_high_binary_eleven_budget)
open OMA.Erdos1052Z11FarThreeNonseedBinaryBound (core45_far_four_step_gap_of_two_nonbinary_primes)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 8000

/-- The four-stage rational gap bounds the eleven exponent in the high binary window. -/
theorem core45_far_e_lt_15369_of_48494_le_m {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 48494 ≤ padicValNat 2 n → n.factorization 11 < 15369 := by
  intro P T hCount hm
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => (10 : ℕ) ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 11 (p + 1)
  let L := (10 : ℕ) ^ 3856
  change e < 15369
  by_contra! he
  obtain ⟨_, hE, hN, _, _⟩ :=
    core45_far_high_binary_counts_and_prime_halves h hS hm4 he4 hb hCore hAbsent hCount hm
  change E.card = 1 at hE
  change N.card = 4 at hN
  have hBudget : e ≤ 560 + ∑ p ∈ N, w p :=
    core45_far_high_binary_eleven_budget h hS hm4 he4 hb hCore hAbsent hCount hm
  obtain ⟨r, hr, hrWeight⟩ : ∃ r ∈ N, 3703 ≤ w r := by
    by_contra! hLow
    have hSum : (∑ p ∈ N, w p) ≤ 4 * 3702 := calc
      _ ≤ ∑ _p ∈ N, 3702 := Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hLow p hp)
      _ = 4 * 3702 := by simp [hN]
    omega
  have hrDvd : (11 : ℕ) ^ 3703 ∣ r + 1 :=
    (pow_dvd_pow 11 hrWeight).trans pow_padicValNat_dvd
  have hFloor : L + 1 < (11 : ℕ) ^ 3703 := by decide +kernel
  have hrBig : L < r :=
    Nat.add_lt_add_iff_right.mp (hFloor.trans_le (Nat.le_of_dvd (Nat.succ_pos r) hrDvd))
  have hElevenBig : L < (11 : ℕ) ^ e :=
    (Nat.lt_succ_self L |>.trans hFloor).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  let A := ∏ p ∈ S.filter (fun p => p ∣ Y), p
  obtain ⟨_, hA, _, hRaw, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hy
  change A ≤ 10 ^ 68 at hA
  change 1 + 11 ^ e = 122 * A * y at hRaw
  have hyBig : L < y := by
    by_contra! hyLo
    have hCap : 1 + 11 ^ e ≤ 122 * 10 ^ 68 * L := by
      rw [hRaw]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 122 hA) hyLo
    have hLower : 122 * 10 ^ 68 * L < (11 : ℕ) ^ 4000 := by decide +kernel
    exact hLower.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega : 4000 ≤ e)).trans
      ((Nat.le_add_left _ 1).trans hCap))
  obtain ⟨hrG, hrB, hrE⟩ := Finset.mem_filter.mp hr
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  have hyRaw : y ∣ 1 + 11 ^ e := by rw [hRaw]; exact dvd_mul_left _ _
  have hry : r ≠ y := fun eq => hrE (eq ▸ hyRaw)
  let R : Finset ℕ := {r, y}
  have hRG : R ⊆ G := Finset.insert_subset hrG (Finset.singleton_subset_iff.mpr hyG)
  have hRCard : R.card = 2 := Finset.card_pair hry
  have hRBig (p : ℕ) (hp : p ∈ R) : L < p := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · simpa only [hp] using hrBig
    · simpa only [hp] using hyBig
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hyP : y ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyG).1).1
  have hyPrime := (hP y hyP).1
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hNotX (p : ℕ) (hp : p ∈ R) : ¬ p ∣ X := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · rw [hp]
      exact fun hrX => hrB (hrX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · rw [hp]
      exact hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  exact core45_far_four_step_gap_of_two_nonbinary_primes h hS hm4 he4 hb hCore hAbsent
    hm hElevenBig hCount hK R hRG hRCard hRBig hNotX

#print axioms core45_far_e_lt_15369_of_48494_le_m

end OMA.Erdos1052Z11FarHighBinaryElevenBound
