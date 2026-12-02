import Erdos1052Z11NineTwoNonseedDirectCofactors
import Erdos1052Z11NineTwoNonseedElevenPowerBound
import Erdos1052Z11NineTwoNonseedElevenCapConstants
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedElevenCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineTwoNonseedDirectCofactors (core45_nine_two_nonseed_direct_cofactors)
open OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound (two_direct_nonseeds_eleven_power_lt)
open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 5000

private theorem raw_eleven_product {e A r s : ℕ} (he4 : e % 4 = 2)
    (hShape : (1 + 11 ^ e) / 122 + 1 = 2 * A * r * s) :
    244 * A * r * s = 11 ^ e + 123 := by
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw := Nat.mul_div_cancel' h122
  calc
    _ = 122 * (2 * A * r * s) := by ring
    _ = 122 * ((1 + 11 ^ e) / 122 + 1) := congrArg (122 * ·) hShape.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hRaw]; omega

/-- When the sole large eleven prime supplies both large nonseeds, the joint
cofactor and their successor valuations bound the eleven exponent. -/
theorem core45_nine_two_nonseeds_eleven_caps {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      1122 ≤ e ∧ e ≤ 125266 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 120102) := by
  intro P T G m e Y E N hCount hNine hOne hTwo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change e % 4 = 2 at he4
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  obtain ⟨r, s, hrs, hPair⟩ := Finset.card_eq_two.mp hTwo
  have hrN : r ∈ N := hPair.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hNPos (p : ℕ) (hp : p ∈ N) : 0 < p :=
    (hPrimeT p (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp : p ∈ G))).pos
  have hr := hNPos r hrN
  have hs := hNPos s hsN
  obtain ⟨_, _, hSCard, hSmall, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSCard hSmall
  have hSmallWeight : (∑ p ∈ S, w p) ≤ 1060 :=
    small_successor_sum_le (size := 11) (by omega)
      (fun p hp => (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos) hSmall (by decide +kernel)
  have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
  have hrNotS : r ∉ ({s} : Finset ℕ) := fun hMem => hrs (Finset.mem_singleton.mp hMem)
  rw [hNine, hTwo, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hBalance
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hWeightLo : 3868 ≤ w r + w s := by omega
  have hWeightHi : w r + w s ≤ m - 386 := by omega
  have hTwoPower (p : ℕ) : (2 : ℕ) ^ w p ≤ p + 1 :=
    Nat.le_of_dvd (Nat.succ_pos p) pow_padicValNat_dvd
  obtain ⟨A, D, F, j, k, hA, hD, hF, hCap, hFarCap, hYShape, hR, hSShape⟩ :=
    core45_nine_two_nonseed_direct_cofactors h hS hm4 he4 hb hCore
      hCount hNine hOne hPair hrs
  have hRaw := raw_eleven_product he4 hYShape
  have heLo : 1122 ≤ e := two_direct_nonseeds_eleven_ge_1122 hr hs hA he4 hWeightLo
    (hTwoPower r) (hTwoPower s) hRaw
  have hBinary := core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change m ≤ (if G.card = 9 then 213670 else 394346) ∧
    ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ (if G.card = 9 then 204882 else 376626)) at hBinary
  rw [if_pos hNine, if_pos hNine] at hBinary
  have hPower := two_direct_nonseeds_eleven_power_lt (C := 10 ^ 508) (L := 490) (q := m - 386)
    hr hs hA hD hF hCap near_correction_lt_eleven_pow_491 ((by decide : 491 ≤ 1122).trans heLo)
    hWeightHi hRaw hR hSShape
  refine ⟨heLo, two_direct_nonseeds_eleven_le_125266 hBinary.1 he4 hPower, ?_⟩
  intro hAbsent
  have hFarPower := two_direct_nonseeds_eleven_power_lt (C := 10 ^ 487) (L := 469) (q := m - 386)
    hr hs hA hD hF (hFarCap hAbsent) far_correction_lt_eleven_pow_470 ((by decide : 470 ≤ 1122).trans heLo)
    hWeightHi hRaw hR hSShape
  exact two_direct_nonseeds_eleven_le_120102 (hBinary.2 hAbsent) he4 hFarPower

#print axioms core45_nine_two_nonseeds_eleven_caps

end OMA.Erdos1052Z11NineTwoNonseedElevenCaps
