import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineSingleElevenSuppliers
import Erdos1052Z11NineSingleEleven6500Cut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineElevenNotSingleLeaf

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineSingleElevenSuppliers (core45_nine_single_eleven_suppliers)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 20000

private theorem one_leaf_correction_cut : 244 * (10 : ℕ) ^ 508 + 123 < 11 ^ 491 := by
  decide +kernel

private theorem one_leaf_eleven_cut :
    (244 : ℕ) * (10 ^ 508 * (2 ^ 1712 * 11 ^ 491)) < 11 ^ 13094 := by
  decide +kernel

private theorem eleven_single_leaf_eleven_power_lt {e a j A D r : ℕ}
    (ha : a ≤ 1712) (hj : j ≤ e) (hD : 0 < D) (hCap : A * D ≤ 10 ^ 508)
    (hRaw : 244 * A * r = 11 ^ e + 123) (hR : r + 1 = 2 ^ a * 11 ^ j * D) :
    (11 : ℕ) ^ e < 11 ^ 13094 := by
  have hDiv : (11 : ℕ) ^ j ∣ r + 1 := ⟨2 ^ a * D, by rw [hR]; ac_rfl⟩
  have hScaled := hDiv.mul_left (244 * A)
  rw [Nat.mul_add, Nat.mul_one, hRaw, Nat.add_assoc] at hScaled
  have hCorrection := (Nat.dvd_add_iff_right (pow_dvd_pow 11 hj)).mpr hScaled
  have hAPart : A ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right A hD).trans hCap
  have hPositive : 0 < 123 + 244 * A := (by decide : 0 < 123).trans_le (Nat.le_add_right _ _)
  have hEu : (11 : ℕ) ^ j ≤ 11 ^ 491 := calc
    _ ≤ 123 + 244 * A := Nat.le_of_dvd hPositive hCorrection
    _ ≤ 244 * 10 ^ 508 + 123 := by
      rw [Nat.add_comm 123]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 244 hAPart) _
    _ ≤ _ := one_leaf_correction_cut.le
  have hBin : (2 : ℕ) ^ a ≤ 2 ^ 1712 := Nat.pow_le_pow_right Nat.zero_lt_two ha
  calc
    (11 : ℕ) ^ e < 11 ^ e + 123 := by omega
    _ = 244 * A * r := hRaw.symm
    _ ≤ 244 * A * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
    _ = 244 * ((A * D) * (2 ^ a * 11 ^ j)) := by rw [hR]; ac_rfl
    _ ≤ 244 * (10 ^ 508 * (2 ^ 1712 * 11 ^ 491)) :=
      Nat.mul_le_mul_left 244 (Nat.mul_le_mul hCap (Nat.mul_le_mul hBin hEu))
    _ < _ := one_leaf_eleven_cut

/-- The unique large eleven factor supplies a large nonseed. If it supplies
only one, that nonseed must itself supply another. -/
theorem core45_nine_eleven_not_single_leaf {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      Y ∈ G ∧ (C Y).Nonempty ∧ ∀ r, C Y = {r} → (C r).Nonempty := by
  intro P T G e Y E C hCount hNine hOne
  let m := padicValNat 2 n
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let R := N.filter (fun p => p ∣ Y + 1)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hYProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hOne
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  have hYG : Y ∈ G := Finset.mem_of_mem_filter _ (hYProd ▸ hyE : Y ∈ E)
  have hYP := hGP hYG
  have hCY : C Y = R := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hpG, hpSucc⟩ := Finset.mem_filter.mp hp
      have hpP := hGP hpG
      obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
      have hpEleven := (Finset.mem_filter.mp hpP).2
      have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG,
        fun hd => hNoBinary p hpPrime hpTwo hpEleven hd Y hYP hpSucc,
        fun hd => hNoEleven p hpPrime hpTwo hpEleven hd Y hYP hpSucc⟩
      exact Finset.mem_filter.mpr ⟨hpN, hpSucc⟩
    · intro p hp
      obtain ⟨hpN, hpSucc⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpN, hpSucc⟩
  obtain ⟨hNonempty, hBinaryWeight⟩ := core45_nine_single_eleven_suppliers
    h hS hm4 he4 hb hCore hCount hNine hOne
  change R.Nonempty at hNonempty
  refine ⟨hYG, hCY.symm ▸ hNonempty, ?_⟩
  intro r hrCY
  by_contra hNone
  have hEmpty : C r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNone
  have hrC : r ∈ C Y := hrCY.symm ▸ Finset.mem_singleton_self r
  obtain ⟨hrG, hrDvd⟩ := Finset.mem_filter.mp hrC
  have hrP := hGP hrG
  have hrY : r < Y := by
    have hTwice := two_mul_le (hP r hrP).1 (hP r hrP).2 (hP Y hYP).1 (hP Y hYP).2 hrDvd
    have hrLo := (hP r hrP).1.two_le
    omega
  have hCard : R.card = 1 := by rw [← hCY, hrCY, Finset.card_singleton]
  have hrWeight : padicValNat 2 (r + 1) ≤ 1712 :=
    hBinaryWeight hCard r (hCY ▸ hrC : r ∈ R)
  change e % 4 = 2 at he4
  have hELo : 13094 ≤ e := core45_nine_single_eleven_exp_ge_13094
    h hS hm4 he4 hb hCore hCount hNine hOne
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  have hYWeight : padicValNat 2 (Y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) (hP Y hYP).1 (hP Y hYP).2 (by omega)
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
  let I : Finset ℕ := {Y, r}
  have hI : I ⊆ G := Finset.insert_subset_iff.mpr ⟨hYG, Finset.singleton_subset_iff.mpr hrG⟩
  obtain ⟨j, D, hData, hCap⟩ := core45_nine_joint_successor_support (I := I)
    h hS hm4 he4 hb hCore hCount hNine hI
  obtain ⟨_, _, hYForm⟩ := hData Y (by simp [I])
  obtain ⟨_, hrSupport, hRForm⟩ := hData r (by simp [I])
  let A := ∏ p ∈ D Y, p
  let F := ∏ p ∈ D r, p
  change Y + 1 = 2 ^ padicValNat 2 (Y + 1) * 11 ^ j Y * A * (∏ p ∈ C Y, p) at hYForm
  change r + 1 = 2 ^ padicValNat 2 (r + 1) * 11 ^ j r * F * (∏ p ∈ C r, p) at hRForm
  have hJZero : j Y = 0 := by
    by_contra hNZ
    have hPow : (11 : ℕ) ∣ 11 ^ j Y := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ j Y by omega))
    rw [hYForm] at hYEleven
    exact hYEleven (((hPow.mul_left _).mul_right _).mul_right _)
  simp only [hYWeight, hJZero, pow_one, pow_zero, mul_one, hrCY, Finset.prod_singleton] at hYForm
  rw [hEmpty, Finset.prod_empty, mul_one] at hRForm
  change (∏ v ∈ I, ∏ p ∈ D v, p) ≤ 10 ^ 508 at hCap
  rw [show I = {Y, r} from rfl, Finset.prod_pair hrY.ne'] at hCap
  change A * F ≤ 10 ^ 508 at hCap
  have hF : 0 < F := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hrSupport p hp) (Nat.succ_pos r)
  have hBound : j r ≤ e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    have hDiv : (11 : ℕ) ^ j r ∣ r + 1 :=
      ⟨2 ^ padicValNat 2 (r + 1) * F, hRForm.trans (by ac_rfl)⟩
    have hYPos := (hP Y hYP).1.pos
    exact (Nat.le_of_dvd (Nat.succ_pos r) hDiv).trans (by omega)
  have hRaw : 244 * A * r = (11 : ℕ) ^ e + 123 := calc
    _ = 122 * (2 * A * r) := by ring
    _ = 122 * (Y + 1) := congrArg (122 * ·) hYForm.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hYRaw]; omega
  have hSmall := eleven_single_leaf_eleven_power_lt hrWeight hBound hF hCap hRaw hRForm
  exact hSmall.not_ge (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hELo)

#print axioms core45_nine_eleven_not_single_leaf

end OMA.Erdos1052Z11NineElevenNotSingleLeaf
