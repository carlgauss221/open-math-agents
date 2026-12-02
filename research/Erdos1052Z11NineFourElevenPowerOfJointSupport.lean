import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineTwoNonseedElevenCaps
import Erdos1052Z11NineSingleEleven6500Cut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourElevenPowerOfJointSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound (two_direct_nonseeds_eleven_power_lt)
open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants (near_correction_lt_eleven_pow_491)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free from Erdos1052Z11Core45FarSieveData
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- The eleven power depends on the cofactors assigned to the supplier and its two direct leaves. -/
theorem core45_nine_four_eleven_power_of_joint_support {n b r s : ℕ} {I : Finset ℕ}
    {j : ℕ → ℕ} {D : ℕ → Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let C (x : ℕ) := G.filter (fun p => p ∣ x + 1)
    let w (x : ℕ) := padicValNat 2 (x + 1)
    let ordinary (x : ℕ) := ∏ d ∈ D x, d
    let C_Y := ordinary Y * ordinary r * ordinary s
    T.card ≤ 20 → G.card = 9 → E.card = 1 → Y ∈ G → r ≠ s →
      ({Y, r, s} : Finset ℕ) ⊆ I → C Y = {r, s} → C r = ∅ → C s = ∅ →
      (∀ p ∈ I, D p ⊆ free b ∪ S ∧ (∀ q ∈ D p, q ∣ p + 1) ∧
        p + 1 = 2 ^ w p * 11 ^ j p * ordinary p * (∏ q ∈ C p, q)) →
      C_Y ≤ 10 ^ 508 → (11 : ℕ) ^ e < (244 * C_Y) ^ 2 * 2 ^ (2 * (w r + w s)) * 11 ^ 980 := by
  intro P T S G e Y E C w ordinary C_Y hCount hNine hOne hYG hrs hSubset hCY hCr hCs hEach hCap
  have hrC : r ∈ C Y := hCY.symm ▸ Finset.mem_insert_self r ({s} : Finset ℕ)
  have hsC : s ∈ C Y := hCY.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrC
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsC
  have hYI : Y ∈ I := hSubset (by simp)
  have hrI : r ∈ I := hSubset (by simp)
  have hsI : s ∈ I := hSubset (by simp)
  obtain ⟨hPrime, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hYP := hGP hYG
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
  obtain ⟨_, hASupport, hYForm⟩ := hEach Y hYI
  obtain ⟨_, hDSupport, hRForm⟩ := hEach r hrI
  obtain ⟨_, hFSupport, hSForm⟩ := hEach s hsI
  have hJZero : j Y = 0 := by
    by_contra hNZ
    have hPow : (11 : ℕ) ∣ 11 ^ j Y := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ j Y by omega))
    rw [hYForm] at hYEleven
    exact hYEleven (((hPow.mul_left _).mul_right _).mul_right _)
  simp only [hYWeight, hJZero, pow_one, pow_zero, mul_one, hCY, Finset.prod_pair hrs] at hYForm
  rw [hCr, Finset.prod_empty, mul_one] at hRForm
  rw [hCs, Finset.prod_empty, mul_one] at hSForm
  have hA : 0 < ordinary Y :=
    Finset.prod_pos fun q hq => Nat.pos_of_dvd_of_pos (hASupport q hq) (Nat.succ_pos Y)
  have hD : 0 < ordinary r :=
    Finset.prod_pos fun q hq => Nat.pos_of_dvd_of_pos (hDSupport q hq) (Nat.succ_pos r)
  have hF : 0 < ordinary s :=
    Finset.prod_pos fun q hq => Nat.pos_of_dvd_of_pos (hFSupport q hq) (Nat.succ_pos s)
  have hYLinear : Y + 1 = 2 * ordinary Y * r * s := by
    simpa only [Nat.mul_assoc] using hYForm
  have hRaw : 244 * ordinary Y * r * s = (11 : ℕ) ^ e + 123 := raw_eleven_product he4 hYLinear
  have hCut : 244 * C_Y < 11 ^ 491 := (Nat.mul_le_mul_left 244 hCap).trans_lt near_correction_lt_eleven_pow_491
  change (11 : ℕ) ^ e < (244 * C_Y) ^ 2 * 2 ^ (2 * (w r + w s)) * 11 ^ (2 * 490)
  exact two_direct_nonseeds_eleven_power_lt (C := C_Y) (L := 490) (q := w r + w s)
    (hPrime r (hGP hrG)).1.pos (hPrime s (hGP hsG)).1.pos hA hD hF le_rfl hCut
    (show 491 ≤ e by omega) le_rfl hRaw hRForm hSForm

#print axioms core45_nine_four_eleven_power_of_joint_support

end OMA.Erdos1052Z11NineFourElevenPowerOfJointSupport
