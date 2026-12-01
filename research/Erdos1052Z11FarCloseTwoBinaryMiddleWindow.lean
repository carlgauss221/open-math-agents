import Erdos1052Z11FarLowerTwoBinaryProfile
import Erdos1052Z11FarHeavyThirdNonseed
import Erdos1052Z11FarTwoStepSophieObstruction
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerTwoBinaryProfile (core45_far_two_eleven_three_nonseeds_and_e_le_2842_at_26530)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (core45_far_heavy_third_nonseed_of_two_large_binary)
open OMA.Erdos1052Z11FarTwoStepSophieObstruction (no_two_step_sophie_supplier)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 12000

/-- The third nonseed with the remaining binary weight cannot be supplied
by an eleven seed prime or by either binary factor through two successors. -/
theorem core45_far_m_le_26526_of_two_large_binary {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → B.card = 2 → m ≤ 26526 := by
  intro P T G m B hCount hB
  change m % 4 = 2 at hm4
  by_contra! hmHigh
  have hm : 26530 ≤ m := by omega
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨_, hN, heBound⟩ := core45_far_two_eleven_three_nonseeds_and_e_le_2842_at_26530
    h hS hm4 he4 hb hCore hAbsent hCount hm hB
  change N.card = 3 at hN
  change e ≤ 2842 at heBound
  obtain ⟨r, hrN, hrWeight, hrNoB, hOther⟩ := core45_far_heavy_third_nonseed_of_two_large_binary
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hN
  have hrPower : (2 : ℕ) ^ (m / 2 - 1320) ∣ r + 1 :=
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd
  have hrLo : 2 ^ (m / 2 - 1320) ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hrPower
  have hEStop : 1 + 11 ^ e < r + 1 := calc
    _ ≤ 1 + 11 ^ 2842 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heBound) 1
    _ < 2 ^ 11945 := by decide +kernel
    _ ≤ 2 ^ (m / 2 - 1320) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := hrLo
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hPart : G = (B ∪ E) ∪ N :=
    (large_seed_support_partition hPrime hBig hm4 he4 hCoprime).1
  obtain ⟨q, hqG, hqLo, hqr⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  change q ∈ G at hqG
  have hqN : q ∈ N := by
    have hqGroups := hqG
    rw [hPart] at hqGroups
    rcases Finset.mem_union.mp hqGroups with hqSeed | hqN
    · rcases Finset.mem_union.mp hqSeed with hqB | hqE
      · exact (hrNoB q hqB hqr).elim
      · have hqY : q ∣ Y := (Finset.mem_filter.mp hqE).2
        have hqRaw := (eleven_normalized_dvd_iff he4 (hPrime q hqG) (hBig q hqG)).mp hqY
        have hqHi := Nat.le_of_dvd (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 (11 ^ e))) hqRaw
        exact (hEStop.not_ge (hqLo.trans hqHi)).elim
    · exact hqN
  obtain ⟨p, hpB, hpq⟩ := hOther q hqN (by omega)
  have hpG := (Finset.mem_filter.mp hpB).1
  have hpRaw : p ∣ 2 ^ m + 1 := (binary_normalized_dvd_iff hm4 (hPrime p hpG)
    ((by decide : (5 : ℕ) ≤ 122).trans_lt (hBig p hpG))).mp (Finset.mem_filter.mp hpB).2
  obtain ⟨A, C, hFactors, _, _, hAHi, hCHi, hAMod, hCMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
  rw [hFactors] at hpRaw
  have hrG := (Finset.mem_filter.mp hrN).1
  rcases (hPrime p hpG).dvd_mul.mp hpRaw with hpA | hpC
  · exact no_two_step_sophie_supplier hm (hPrime p hpG).pos (hPrime q hqG).pos
      (hPrime r hrG).pos hAHi hAMod hpA hpq hrPower hqr
  · exact no_two_step_sophie_supplier hm (hPrime p hpG).pos (hPrime q hqG).pos
      (hPrime r hrG).pos hCHi hCMod hpC hpq hrPower hqr

/-- At or above 26530 the large binary seed support contains at least three primes. -/
theorem core45_far_three_large_binary_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → 26530 ≤ m → 3 ≤ B.card := by
  intro P T G m B hCount hm
  have hMin : 2 ≤ B.card := by
    simpa only [B, G, T, P, m, Finset.filter_comm] using
      (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  by_contra! hSmall
  have hB : B.card = 2 := by omega
  have hBound := core45_far_m_le_26526_of_two_large_binary h hS hm4 he4 hb hCore hAbsent hCount hB
  change m ≤ 26526 at hBound
  omega

#print axioms core45_far_m_le_26526_of_two_large_binary
#print axioms core45_far_three_large_binary_of_26530_le

end OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow
