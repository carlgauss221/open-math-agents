import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineElevenNotSingleLeaf
import Erdos1052Z11NineSingleElevenSuppliers
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11NineExcludeOneElevenTwoNonseeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineElevenChainCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11NineElevenNotSingleLeaf (core45_nine_eleven_not_single_leaf)
open OMA.Erdos1052Z11NineSingleElevenSuppliers (core45_nine_single_eleven_suppliers)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds (core45_nine_one_eleven_remaining_counts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- A two-step chain from the sole eleven factor has a joint ordinary cofactor and binary weight budget. -/
theorem core45_nine_eleven_chain_cofactors {n b r s : ℕ}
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
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → C Y = {r} → C r = {s} → C s = ∅ →
      ∃ A D F j k : ℕ,
        0 < r ∧ 0 < s ∧ 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 508 ∧
        w r ≤ 1712 ∧ w r + w s ≤ m - 384 ∧ 244 * A * r = 11 ^ e + 123 ∧
        r + 1 = 2 ^ w r * 11 ^ j * D * s ∧ s + 1 = 2 ^ w s * 11 ^ k * F := by
  intro P T G m e Y E C w hCount hNine hOne hCY hCr hCs
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let R := N.filter (fun p => p ∣ Y + 1)
  have hYG : Y ∈ G := (core45_nine_eleven_not_single_leaf h hS hm4 he4 hb hCore hCount hNine hOne).1
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hYP := hGP hYG
  have hChild {u p : ℕ} (huG : u ∈ G) (hpC : p ∈ C u) : p ∈ N ∧ p < u := by
    obtain ⟨hpG, hpSucc⟩ := Finset.mem_filter.mp hpC
    have hpP := hGP hpG
    have huP := hGP huG
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p hpP
    have hpEleven := (Finset.mem_filter.mp hpP).2
    refine ⟨Finset.mem_filter.mpr ⟨hpG, ?_, ?_⟩, ?_⟩
    · exact fun hd => hNoBinary p hpPrime hpTwo hpEleven hd u huP hpSucc
    · exact fun hd => hNoEleven p hpPrime hpTwo hpEleven hd u huP hpSucc
    · have hTwice := two_mul_le hpPrime hpTwo (hPrime u huP).1 (hPrime u huP).2 hpSucc
      have hpLo := hpPrime.two_le
      omega
  have hrC : r ∈ C Y := hCY.symm ▸ Finset.mem_singleton_self r
  obtain ⟨hrN, hrY⟩ := hChild hYG hrC
  have hrG := hNG hrN
  have hsC : s ∈ C r := hCr.symm ▸ Finset.mem_singleton_self s
  obtain ⟨hsN, hsR⟩ := hChild hrG hsC
  have hsG := hNG hsN
  have hCYR : C Y = R := by
    apply Finset.Subset.antisymm
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(hChild hYG hp).1, (Finset.mem_filter.mp hp).2⟩
    · intro p hp
      obtain ⟨hpN, hpSucc⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hNG hpN, hpSucc⟩
  have hRCard : R.card = 1 := by rw [← hCYR, hCY, Finset.card_singleton]
  have hrWeight : w r ≤ 1712 :=
    (core45_nine_single_eleven_suppliers h hS hm4 he4 hb hCore hCount hNine hOne).2
      hRCard r (hCYR ▸ hrC : r ∈ R)
  have hNCap : N.card ≤ 4 := by
    rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore hCount hNine hOne with
      ⟨_, hThree⟩ | ⟨_, hFour⟩
    · change N.card = 3 at hThree
      omega
    · change N.card = 4 at hFour
      omega
  have hNSum : w r + w s ≤ ∑ p ∈ N, w p := calc
    _ = ∑ p ∈ ({r, s} : Finset ℕ), w p := by rw [Finset.sum_pair hsR.ne']
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hsN)) (fun _ _ _ => Nat.zero_le _)
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  have hPairWeight : w r + w s ≤ m - 384 := by omega
  change e % 4 = 2 at he4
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
  simp only [hYWeight, hJZero, pow_one, pow_zero, mul_one, hCY, Finset.prod_singleton] at hYForm
  rw [hCr, Finset.prod_singleton] at hRForm
  rw [hCs, Finset.prod_empty, mul_one] at hSForm
  have hYOut : Y ∉ ({r, s} : Finset ℕ) := by simp [hrY.ne', (hsR.trans hrY).ne']
  change (∏ v ∈ I, ∏ p ∈ U v, p) ≤ 10 ^ 508 at hCap
  rw [show I = {Y, r, s} from rfl, Finset.prod_insert hYOut, Finset.prod_pair hsR.ne', ← Nat.mul_assoc] at hCap
  change A * D * F ≤ 10 ^ 508 at hCap
  have hA : 0 < A := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hASupport p hp) (Nat.succ_pos Y)
  have hD : 0 < D := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hDSupport p hp) (Nat.succ_pos r)
  have hF : 0 < F := Finset.prod_pos fun p hp => Nat.pos_of_dvd_of_pos (hFSupport p hp) (Nat.succ_pos s)
  have hRaw : 244 * A * r = (11 : ℕ) ^ e + 123 := calc
    _ = 122 * (2 * A * r) := by ring
    _ = 122 * (Y + 1) := congrArg (122 * ·) hYForm.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hYRaw]; omega
  exact ⟨A, D, F, j r, j s, (hPrime r (hGP hrG)).1.pos, (hPrime s (hGP hsG)).1.pos,
    hA, hD, hF, hCap, hrWeight, hPairWeight, hRaw, hRForm, hSForm⟩

#print axioms core45_nine_eleven_chain_cofactors

end OMA.Erdos1052Z11NineElevenChainCofactors
