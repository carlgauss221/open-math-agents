import Erdos1052Z11NineThreeNonseedBinaryFloor
import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineElevenNotSingleLeaf
import Erdos1052Z11NineTwoNonseedElevenCaps
import Erdos1052Z11NineSingleEleven6500Cut
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourTwoDirectElevenBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11NineElevenNotSingleLeaf (core45_nine_eleven_not_single_leaf)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound (two_direct_nonseeds_eleven_power_lt)
open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants (near_correction_lt_eleven_pow_491)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps
open private direct_pair_power_cut from Erdos1052Z11NineThreeNonseedBinaryFloor

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 40000

/-- Two direct eleven leaves bound both the binary exponent and the remaining nonseed weight. -/
theorem core45_nine_four_two_direct_eleven_bounds {n b r s : ℕ}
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
    let E := G.filter (fun x => x ∣ Y)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    let w (x : ℕ) := padicValNat 2 (x + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      r ≠ s → C Y = {r, s} → C r = ∅ → C s = ∅ →
        19646 ≤ m ∧ 19259 ≤ w r + w s ∧
          (∑ x ∈ (N.erase r).erase s, w x) ≤ m - 19643 := by
  intro P T G m e Y E N C w hCount hNine hOne hFour hrs hCY hCr hCs
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hYG : Y ∈ G := (core45_nine_eleven_not_single_leaf h hS hm4 he4 hb hCore hCount hNine hOne).1
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hYP := hGP hYG
  have hChild {x : ℕ} (hx : x ∈ C Y) : x ∈ N ∧ x < Y := by
    obtain ⟨hxG, hxDvd⟩ := Finset.mem_filter.mp hx
    have hxP := hGP hxG
    obtain ⟨hxPrime, hxTwo⟩ := hPrime x hxP
    have hxEleven := (Finset.mem_filter.mp hxP).2
    refine ⟨Finset.mem_filter.mpr ⟨hxG, ?_, ?_⟩, ?_⟩
    · exact fun hd => hNoBinary x hxPrime hxTwo hxEleven hd Y hYP hxDvd
    · exact fun hd => hNoEleven x hxPrime hxTwo hxEleven hd Y hYP hxDvd
    · have hTwice := two_mul_le hxPrime hxTwo (hPrime Y hYP).1 (hPrime Y hYP).2 hxDvd
      have hxLo := hxPrime.two_le
      omega
  have hrC : r ∈ C Y := hCY.symm ▸ Finset.mem_insert_self r ({s} : Finset ℕ)
  have hsC : s ∈ C Y := hCY.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  obtain ⟨hrN, hrY⟩ := hChild hrC
  obtain ⟨hsN, hsY⟩ := hChild hsC
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsN
  have hsEraseR : s ∈ N.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hsN⟩
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ x ∈ S, w x) + (G.card - N.card) + (∑ x ∈ N, w x) + 379 at hSplit
  rw [hNine, hFour, ← Finset.sum_erase_add N w hrN, ← Finset.sum_erase_add (N.erase r) w hsEraseR] at hSplit
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have heLo : 13094 ≤ e :=
    core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  have hYWeight : w Y = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) (hPrime Y hYP).1 (hPrime Y hYP).2 (by omega)
      (by simpa only [Nat.add_comm] using hYSeed)
  have hYEleven : ¬ (11 : ℕ) ∣ Y + 1 := by
    intro hd
    have hScaled := hd.mul_left 122
    rw [Nat.mul_add, Nat.mul_one, hYRaw] at hScaled
    have hDiv : (11 : ℕ) ∣ 11 ^ e + 123 := by
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hEleven : (11 : ℕ) ∣ 11 ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ (11 : ℕ) ∣ 123) ((Nat.dvd_add_iff_right hEleven).mpr hDiv)
  let I : Finset ℕ := {Y, r, s}
  have hI : I ⊆ G := Finset.insert_subset hYG
    (Finset.insert_subset hrG (Finset.singleton_subset_iff.mpr hsG))
  obtain ⟨j, U, hShape, hCap⟩ := core45_nine_joint_successor_support (I := I)
    h hS hm4 he4 hb hCore hCount hNine hI
  obtain ⟨_, hASupport, hYForm⟩ := hShape Y (by simp [I])
  obtain ⟨_, hDSupport, hRForm⟩ := hShape r (by simp [I])
  obtain ⟨_, hFSupport, hSForm⟩ := hShape s (by simp [I])
  let A := ∏ p ∈ U Y, p
  let D := ∏ p ∈ U r, p
  let F := ∏ p ∈ U s, p
  change Y + 1 = 2 ^ w Y * 11 ^ j Y * A * (∏ p ∈ C Y, p) at hYForm
  change r + 1 = 2 ^ w r * 11 ^ j r * D * (∏ p ∈ C r, p) at hRForm
  change s + 1 = 2 ^ w s * 11 ^ j s * F * (∏ p ∈ C s, p) at hSForm
  have hJZero : j Y = 0 := by
    by_contra hNZ
    have hPow : (11 : ℕ) ∣ 11 ^ j Y := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ j Y by omega))
    rw [hYForm] at hYEleven
    exact hYEleven (((hPow.mul_left _).mul_right _).mul_right _)
  simp only [hYWeight, hJZero, pow_one, pow_zero, mul_one, hCY, Finset.prod_pair hrs] at hYForm
  rw [hCr, Finset.prod_empty, mul_one] at hRForm
  rw [hCs, Finset.prod_empty, mul_one] at hSForm
  have hYOut : Y ∉ ({r, s} : Finset ℕ) := by simp [hrY.ne', hsY.ne']
  change (∏ v ∈ I, ∏ p ∈ U v, p) ≤ 10 ^ 508 at hCap
  rw [show I = {Y, r, s} from rfl, Finset.prod_insert hYOut, Finset.prod_pair hrs, ← Nat.mul_assoc] at hCap
  change A * D * F ≤ 10 ^ 508 at hCap
  have hA : 0 < A := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hASupport p hp) (Nat.succ_pos Y)
  have hD : 0 < D := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hDSupport p hp) (Nat.succ_pos r)
  have hF : 0 < F := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hFSupport p hp) (Nat.succ_pos s)
  have hYLinear : Y + 1 = 2 * A * r * s := by simpa only [Nat.mul_assoc] using hYForm
  have hRaw : 244 * A * r * s = (11 : ℕ) ^ e + 123 := raw_eleven_product he4 hYLinear
  have hDirectWeight : 19259 ≤ w r + w s := by
    by_contra! hBelow
    have hQ : w r + w s ≤ 19258 := by omega
    have hUpper := two_direct_nonseeds_eleven_power_lt (C := 10 ^ 508) (L := 490) (q := 19258)
      (hPrime r (hGP hrG)).1.pos (hPrime s (hGP hsG)).1.pos hA hD hF hCap
      near_correction_lt_eleven_pow_491 (show 491 ≤ e by omega) hQ hRaw hRForm hSForm
    have hLower : (11 : ℕ) ^ 13094 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) heLo
    exact hUpper.not_ge (direct_pair_power_cut.trans hLower)
  exact ⟨by omega, hDirectWeight, by omega⟩

#print axioms core45_nine_four_two_direct_eleven_bounds

end OMA.Erdos1052Z11NineFourTwoDirectElevenBounds
