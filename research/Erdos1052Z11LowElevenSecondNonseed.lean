import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LowElevenSecondNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 2504

/-- At the two short eleven exponents, eighteen exteriors and the three
specified seed factors leave a second large prime that divides neither seed. -/
theorem core45_short_eleven_second_large_nonseed_above_five {n b r u v y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → r ∈ T → u ∈ T → v ∈ T → y ∈ T → ([r, u, v, y] : List ℕ).Nodup →
    10 ^ 77 < r → (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) →
    u ∣ 2 ^ m + 1 → v ∣ 2 ^ m + 1 → y ∣ 1 + 11 ^ e →
    ∃ s ∈ T, s ≠ r ∧ s ≠ u ∧ s ≠ v ∧ s ≠ y ∧ 5 * 10 ^ 45 < s ∧
      (¬ s ∣ 2 ^ m + 1) ∧ (¬ s ∣ 1 + 11 ^ e) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 18 → r ∈ T → u ∈ T → v ∈ T → y ∈ T → _
  intro hCount hr hu hv hy hDistinct hrBig hrNoBinary hrNoEleven huBinary hvBinary hyEleven
  by_contra hNo
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 382 ∨ e = 386 at heShort
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hSeed (p : ℕ) (hp : p ∈ T) (hpNe : p ≠ r) (hpBig : 5 * 10 ^ 45 < p) :
      p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
    by_contra! hNeither
    have hpU : p ≠ u := fun heq => hNeither.1 (heq ▸ huBinary)
    have hpV : p ≠ v := fun heq => hNeither.1 (heq ▸ hvBinary)
    have hpY : p ≠ y := fun heq => hNeither.2 (heq ▸ hyEleven)
    exact hNo ⟨p, hp, hpNe, hpU, hpV, hpY, hpBig, hNeither.1, hNeither.2⟩
  have hSeedWeight (p : ℕ) (hp : p ∈ T) (hpSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) :
      w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hp).1
    rcases hpSeed with hB | hY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hB
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hY)
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hr).1
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hrDiv : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hrP).mul_left _
  have hrSucc := (hrPrime.dvd_mul.mp hrDiv).resolve_left
    (fun hSeeds => (hrPrime.dvd_mul.mp hSeeds).elim hrNoBinary hrNoEleven)
  obtain ⟨q, hqP, hqDvd⟩ := (hrPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSucc
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hqAfter : r + 1 ≤ q := by
    have hTwice := two_mul_le hrPrime hrTwo hqPrime hqTwo hqDvd
    have hrLo := hrPrime.two_le
    omega
  have hqBig : 5 * 10 ^ 45 < q :=
    ((by decide +kernel : 5 * (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig).trans_le
      ((Nat.le_succ r).trans hqAfter)
  have hCoreBound : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 5 * 10 ^ 45 := by
    decide +kernel
  have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP, fun hqC => hqBig.not_ge (hCoreBound b hb q hqC).le⟩
  have hqBound : q ≤ 2 ^ (m / 2 + 1) := by
    rcases hSeed q hqT (by omega) hqBig with hqB | hqE
    · obtain ⟨A, B, hEq, hALo, hBLo, hAHi, hBHi, _, _⟩ :=
        binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
      have hAPos : 0 < A := (Nat.pow_pos Nat.zero_lt_two).trans_le hALo
      have hBPos : 0 < B := (Nat.pow_pos Nat.zero_lt_two).trans_le hBLo
      rw [hEq] at hqB
      rcases hqPrime.dvd_mul.mp hqB with hqA | hqB
      · exact (Nat.le_of_dvd hAPos hqA).trans hAHi
      · exact (Nat.le_of_dvd hBPos hqB).trans hBHi
    · have hSeedBound : 1 + 11 ^ e ≤ (2 : ℕ) ^ 2504 := by
        rcases heShort with he | he <;> rw [he] <;> decide +kernel
      exact (Nat.le_of_dvd (by positivity) hqE).trans
        (hSeedBound.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have hrWeight : w r ≤ m / 2 + 1 := by
    have hPow : (2 : ℕ) ^ w r ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ((hPow.trans hqAfter).trans hqBound)
  let U := ([r, u, v, y] : List ℕ).toFinset
  have hU : U ⊆ T := by
    intro p hp
    simp only [U, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hr
    · exact hu
    · exact hv
    · exact hy
  have hUCard : U.card = 4 := List.toFinset_card_of_nodup hDistinct
  have hUWeight : (∑ p ∈ U, w p) = w r + 3 := by
    change (∑ p ∈ ([r, u, v, y] : List ℕ).toFinset, w p) = _
    rw [List.sum_toFinset _ hDistinct]
    simp [hSeedWeight u hu (Or.inl huBinary), hSeedWeight v hv (Or.inl hvBinary),
      hSeedWeight y hy (Or.inr hyEleven)]
  have hTailCard : (T \ U).card ≤ 14 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hTailWeight (p : ℕ) (hp : p ∈ T \ U) : w p ≤ 151 := by
    obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hp
    by_cases hpSmall : p ≤ 5 * 10 ^ 45
    · exact binary_weight_le_of_bound (Nat.lt_succ_of_le hpSmall) (by decide +kernel)
    have hpNe : p ≠ r := fun heq => hpU (by simp [U, heq])
    rw [hSeedWeight p hpT (hSeed p hpT hpNe (lt_of_not_ge hpSmall))]
    decide
  have hTailSum : (∑ p ∈ T \ U, w p) ≤ 14 * 151 := calc
    _ ≤ ∑ _p ∈ T \ U, 151 := Finset.sum_le_sum hTailWeight
    _ = (T \ U).card * 151 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hTailCard
  have hBalance : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff hU, hUWeight] at hBalance
  omega

/-- The second prime that divides neither seed also exceeds the smaller cutoff. -/
theorem core45_short_eleven_second_large_nonseed {n b r u v y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → r ∈ T → u ∈ T → v ∈ T → y ∈ T → ([r, u, v, y] : List ℕ).Nodup →
    10 ^ 77 < r → (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) →
    u ∣ 2 ^ m + 1 → v ∣ 2 ^ m + 1 → y ∣ 1 + 11 ^ e →
    ∃ s ∈ T, s ≠ r ∧ s ≠ u ∧ s ≠ v ∧ s ≠ y ∧ 10 ^ 45 < s ∧
      (¬ s ∣ 2 ^ m + 1) ∧ (¬ s ∣ 1 + 11 ^ e) := by
  dsimp only
  intro hCount hr hu hv hy hDistinct hrBig hrNoBinary hrNoEleven huBinary hvBinary hyEleven
  obtain ⟨s, hs, hsr, hsu, hsv, hsy, hsBig, hsB, hsE⟩ :=
    core45_short_eleven_second_large_nonseed_above_five h hS hm4 he4 hb hCore heShort
      hCount hr hu hv hy hDistinct hrBig hrNoBinary hrNoEleven huBinary hvBinary hyEleven
  exact ⟨s, hs, hsr, hsu, hsv, hsy, (by decide : (10 : ℕ) ^ 45 ≤ 5 * 10 ^ 45).trans_lt hsBig,
    hsB, hsE⟩

#print axioms core45_short_eleven_second_large_nonseed_above_five
#print axioms core45_short_eleven_second_large_nonseed

end OMA.Erdos1052Z11LowElevenSecondNonseed
