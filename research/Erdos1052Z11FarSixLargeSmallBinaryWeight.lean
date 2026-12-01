import Erdos1052Z11PureHighBinarySuccessors
import Erdos1052Z11FarSmallElevenProductAtTwenty
import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11SixLargePrefixWeightCaps
import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (core45_far_nine_small_exteriors_catalog)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11SixLargePrefixWeightCaps (far_six_large_prefix_binary_weight_le)
open OMA.Erdos1052Z11PureHighBinarySuccessors (pureHighBinaryPrimes pure_high_binary_prime_mem)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512

/-- Among small exteriors outside either core, four primes account for
all binary successor weight above 126. -/
theorem core45_small_high_binary_weight_mem {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    p ∈ (P \ C).filter (fun q => q ≤ 10 ^ 45) →
      127 ≤ padicValNat 2 (p + 1) → p ∈ pureHighBinaryPrimes := by
  intro P C hp hw
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hpT
  have hFloor := floor_and_cases_of_balance hP E hm4 he4 hb hCP
  have haDvd : (2 : ℕ) ^ 127 ∣ p + 1 := two_pow_dvd_of_binary_weight hw
  have hSmall (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hrDvd : r ∣ p + 1) : r < 907039141 := by
    have hCoprime : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hrTwo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd).symm
    have hDvd := (hCoprime.pow_left 127).mul_dvd_of_dvd_of_dvd haDvd hrDvd
    by_contra! hrBig
    have hBound : (2 : ℕ) ^ 127 * 907039141 ≤ 10 ^ 45 + 1 :=
      (Nat.mul_le_mul_left _ hrBig).trans ((Nat.le_of_dvd (Nat.succ_pos p) hDvd).trans
        (Nat.succ_le_succ hpHi))
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 127 * 907039141 ≤ 10 ^ 45 + 1) hBound
  have hFactors (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11) (hrDvd : r ∣ p + 1) : r ∈ C := by
    have hMem := (facts hP (supported_eleven (e := n.factorization 11)) E).1
      r hr hrTwo (by simpa only [Finset.mem_singleton] using hr11) p hpP hrDvd
    by_contra hrC
    have hR := (hFloor r hMem hrC).1
    have hLo := hSmall r hr hrTwo hrDvd
    omega
  obtain ⟨hFree, hNo11, hCover⟩ := free_data b hb
  obtain ⟨a, j, _, F, hF, hShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hCP hFree hNo11 hCover hpP hpC hFactors
  have hFEmpty : F = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨r, hr⟩
    have hrFree := hF hr
    obtain ⟨hrPrime, hrTwo⟩ := hP r (hCP (hFree hrFree))
    have hrDvd : r ∣ p + 1 := by
      rw [hShape]
      exact (Finset.dvd_prod_of_mem (fun k : ℕ => k) hr).trans (dvd_mul_left _ _)
    exact (hSmall r hrPrime hrTwo hrDvd).not_ge (free_lower b hb r hrFree)
  rw [hFEmpty, Finset.prod_empty, Nat.mul_one] at hShape
  have hCoprime : Nat.Coprime ((2 : ℕ) ^ 127) (11 ^ j) :=
    ((by decide : Nat.Coprime 2 11).pow_left 127).pow_right j
  have haDvd' := hCoprime.dvd_mul_right.mp (hShape ▸ haDvd)
  have haLo := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (2 : ℕ) ^ a ≠ 0 by positivity)).mp haDvd'
  rw [Nat.factorization_pow_self Nat.prime_two] at haLo
  have hpLo := (hFloor p hpP hpC).1
  exact pure_high_binary_prime_mem (hP p hpP).1 (by omega) hpHi haLo hShape

set_option linter.unusedVariables false in
/-- Among small exteriors outside a distant core, four primes account for
all binary successor weight above 126. -/
theorem core45_far_small_high_binary_weight_mem {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    p ∈ (P \ C).filter (fun q => q ≤ 10 ^ 45) →
      127 ≤ padicValNat 2 (p + 1) → p ∈ pureHighBinaryPrimes := by
  intro P C hp hw
  exact core45_small_high_binary_weight_mem h hS hm4 he4 hb hCore hp hw

private theorem excess_sum :
    (∑ p ∈ pureHighBinaryPrimes, (padicValNat 2 (p + 1) - 126)) = 28 := by
  decide +kernel

/-- Apart from a total excess of 28, the small exteriors have weight at most 126 each. -/
theorem core45_small_subset_binary_weight_le {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    U ⊆ S → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 126 * U.card + 28 := by
  intro P T S hUS
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hHigh : U.filter (fun p => 126 < w p) ⊆ pureHighBinaryPrimes := fun p hp =>
    core45_small_high_binary_weight_mem h hS hm4 he4 hb hCore
      (hUS (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
  have hExcess : (∑ p ∈ U, (w p - 126)) ≤ 28 := calc
    _ = ∑ p ∈ U.filter (fun p => 126 < w p), (w p - 126) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hWeight : 126 < w p
      · rw [if_pos hWeight]
      · rw [if_neg hWeight, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hWeight)]
    _ ≤ ∑ p ∈ pureHighBinaryPrimes, (w p - 126) :=
      Finset.sum_le_sum_of_subset_of_nonneg hHigh fun _ _ _ => Nat.zero_le _
    _ = 28 := excess_sum
  calc
    _ ≤ ∑ p ∈ U, (126 + (w p - 126)) := Finset.sum_le_sum fun p _ => by
      change w p ≤ 126 + (w p - 126)
      omega
    _ = 126 * U.card + ∑ p ∈ U, (w p - 126) := by
      simp [Finset.sum_add_distrib, Nat.mul_comm 126 U.card]
    _ ≤ 126 * U.card + 28 := Nat.add_le_add_left hExcess _

set_option linter.unusedVariables false in
/-- Apart from a total excess of 28, the small exteriors have weight at most 126 each. -/
theorem core45_far_small_subset_binary_weight_le {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    U ⊆ S → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 126 * U.card + 28 := by
  intro P T S hUS
  exact core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore hUS

/-- The nine-prime prefix and the remaining at most five small exteriors
have total binary successor weight at most 1278. -/
theorem core45_far_six_large_small_binary_weight_le_1278 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1278 := by
  intro P T S G hCount hG
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  obtain ⟨A, hAS, hACard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
  change A ⊆ S at hAS
  have hA := far_six_large_prefix_binary_weight_le hACard.le hCat
  have hR := core45_far_small_subset_binary_weight_le (U := S \ A) h hS hm4 he4 hb hCore hAbsent
    (show S \ A ⊆ S from Finset.sdiff_subset)
  rw [Finset.card_sdiff_of_subset hAS, hACard] at hR
  rw [← Finset.sum_sdiff hAS]
  omega

#print axioms core45_small_high_binary_weight_mem
#print axioms core45_small_subset_binary_weight_le
#print axioms core45_far_small_high_binary_weight_mem
#print axioms core45_far_small_subset_binary_weight_le
#print axioms core45_far_six_large_small_binary_weight_le_1278

end OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight
