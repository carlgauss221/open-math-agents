import Erdos1052Z11NineThreeDirectNonseedCofactors
import Erdos1052Z11NineSophiePairBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourSuccessorCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (prime_dvd_successor_iff_dvd_odd_part)
open OMA.Erdos1052Z11ExactOddSuccessorSupport (core45_exact_odd_successor_support)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5000

/-- Four distinct large exterior sources share the ordinary cofactor budget.
The factors exceeding the cutoff are recorded explicitly for each successor. -/
theorem core45_nine_four_successor_cofactors {n b r s t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let L (v : ℕ) := ∏ p ∈ G.filter (fun p => p ∣ v + 1), p
    let w (v : ℕ) := padicValNat 2 (v + 1)
    T.card ≤ 20 → G.card = 9 → Y ∈ G → r ∈ G → s ∈ G → t ∈ G →
      r < Y → s < Y → t < Y → r ≠ s → r ≠ t → s ≠ t →
      ∃ A D F J j k l : ℕ,
        0 < A ∧ 0 < D ∧ 0 < F ∧ 0 < J ∧ A * D * F * J ≤ 10 ^ 508 ∧
        j ≤ e ∧ k ≤ e ∧ l ≤ e ∧
        244 * A * L Y = 11 ^ e + 123 ∧
        r + 1 = 2 ^ w r * 11 ^ j * D * L r ∧
        s + 1 = 2 ^ w s * 11 ^ k * F * L s ∧
        t + 1 = 2 ^ w t * 11 ^ l * J * L t := by
  intro P T G e Y L w hCount hNine hYG hrG hsG htG hr hs ht hrs hrt hst
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeCore := (free_data b hb).1
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset (hFreeCore.trans hCoreP) hSP
  have hFreeDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun p hpFree hpS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).2 (hFreeCore hpFree)
  have hYP := hGP hYG
  have hShape {v : ℕ} (hvT : v ∈ T) :
      ∃ (j : ℕ) (C : Finset ℕ), C ⊆ free b ∪ S ∧ (∀ p ∈ C, p ∣ v + 1) ∧
        v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ j * (∏ p ∈ C, p) *
          ∏ p ∈ G.filter (fun p => p ∣ v + 1), p := by
    let w := padicValNat 2 (v + 1)
    let V := (v + 1) / 2 ^ w
    let U := S.filter (fun p => p ∣ V)
    let H := G.filter (fun p => p ∣ v + 1)
    let W := T.filter (fun p => p ∣ V)
    have hV : v + 1 = 2 ^ w * V :=
      (Nat.mul_div_cancel' (pow_padicValNat_dvd : (2 : ℕ) ^ w ∣ v + 1)).symm
    have hVDvd : V ∣ v + 1 := hV.symm ▸ dvd_mul_left V (2 ^ w)
    obtain ⟨j, C, hC, hExact⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hvT hV
    change V = 11 ^ j * (∏ p ∈ C, p) * ∏ p ∈ W, p at hExact
    have hW : W = U ∪ H := by
      apply Finset.Subset.antisymm
      · intro p hpW
        obtain ⟨hpT, hpV⟩ := Finset.mem_filter.mp hpW
        by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpV⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩, hpV.trans hVDvd⟩)
      · intro p hp
        rcases Finset.mem_union.mp hp with hpU | hpH
        · obtain ⟨hpS, hpV⟩ := Finset.mem_filter.mp hpU
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpS, hpV⟩
        · obtain ⟨hpG, hpSucc⟩ := Finset.mem_filter.mp hpH
          obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpG,
            (prime_dvd_successor_iff_dvd_odd_part hpPrime hpTwo hV).mp hpSucc⟩
    have hUH : Disjoint U H := Finset.disjoint_left.mpr fun p hpU hpH =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpH : p ∈ G)).2.not_ge
        (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpU : p ∈ S)).2
    have hUS : U ⊆ S := Finset.filter_subset _ _
    have hCU : Disjoint C U := hFreeDisjoint.mono hC hUS
    refine ⟨j, C ∪ U, Finset.union_subset_union hC hUS, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpC | hpU
      · apply Nat.dvd_trans _ hVDvd
        rw [hExact]
        exact ((Finset.dvd_prod_of_mem id hpC).mul_left _).mul_right _
      · exact (Finset.mem_filter.mp hpU).2.trans hVDvd
    · calc
        v + 1 = 2 ^ w * V := hV
        _ = 2 ^ w * 11 ^ j * (∏ p ∈ C ∪ U, p) * ∏ p ∈ H, p := by
          rw [hExact, hW, Finset.prod_union hUH, Finset.prod_union hCU]
          ac_rfl
  change e % 4 = 2 at he4
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  obtain ⟨i, U, hU, hUDvd, hYShape⟩ := hShape (v := Y) (hGT hYG)
  obtain ⟨j, V, hV, hVDvd, hRShape⟩ := hShape (hGT hrG)
  obtain ⟨k, W, hW, hWDvd, hSShape⟩ := hShape (hGT hsG)
  obtain ⟨l, Z, hZ, hZDvd, hTShape⟩ := hShape (hGT htG)
  have hYWeight : padicValNat 2 (Y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) (hP Y hYP).1 (hP Y hYP).2 (by omega)
      (by simpa only [Nat.add_comm] using hYSeed)
  have hElevenSucc : ¬ 11 ∣ Y + 1 := by
    intro hd
    have hSum : 11 ∣ (11 : ℕ) ^ e + 123 := by
      have hScaled := hd.mul_left 122
      rw [Nat.mul_add, Nat.mul_one, hYRaw] at hScaled
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hElevenPow : 11 ∣ (11 : ℕ) ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ 11 ∣ (123 : ℕ)) ((Nat.dvd_add_iff_right hElevenPow).mpr hSum)
  have hi : i = 0 := by
    by_contra hi
    have hiPow : 11 ∣ (11 : ℕ) ^ i := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ i by omega))
    rw [hYShape] at hElevenSucc
    exact hElevenSucc (((hiPow.mul_left _).mul_right _).mul_right _)
  have hSeparate {u v : ℕ} {L K : Finset ℕ} (huP : u ∈ P) (hvP : v ∈ P)
      (huv : u ≠ v) (hL : L ⊆ free b ∪ S)
      (hLDvd : ∀ p ∈ L, p ∣ u + 1) (hKDvd : ∀ p ∈ K, p ∣ v + 1) : Disjoint L K := by
    refine Finset.disjoint_left.mpr fun p hpL hpK => ?_
    have hpP := hFreeSmall (hL hpL)
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    exact huv (hUnique p hpPrime hpTwo (Finset.mem_filter.mp hpP).2 u huP v hvP
      (hLDvd p hpL) (hKDvd p hpK))
  have hUV := hSeparate hYP (hGP hrG) hr.ne' hU hUDvd hVDvd
  have hUW := hSeparate hYP (hGP hsG) hs.ne' hU hUDvd hWDvd
  have hUZ := hSeparate hYP (hGP htG) ht.ne' hU hUDvd hZDvd
  have hVW := hSeparate (hGP hrG) (hGP hsG) hrs hV hVDvd hWDvd
  have hVZ := hSeparate (hGP hrG) (hGP htG) hrt hV hVDvd hZDvd
  have hWZ := hSeparate (hGP hsG) (hGP htG) hst hW hWDvd hZDvd
  have hUVW : Disjoint (U ∪ V) W := Finset.disjoint_union_left.mpr ⟨hUW, hVW⟩
  have hUVZ : Disjoint (U ∪ V) Z := Finset.disjoint_union_left.mpr ⟨hUZ, hVZ⟩
  have hUVWZ : Disjoint ((U ∪ V) ∪ W) Z := Finset.disjoint_union_left.mpr ⟨hUVZ, hWZ⟩
  let A := ∏ p ∈ U, p
  let D := ∏ p ∈ V, p
  let F := ∏ p ∈ W, p
  let J := ∏ p ∈ Z, p
  have hPos {L : Finset ℕ} (hL : L ⊆ free b ∪ S) : 0 < ∏ p ∈ L, p :=
    Finset.prod_pos fun p hp => (hP p (hFreeSmall (hL hp))).1.pos
  have hJoint : A * D * F * J ≤ 10 ^ 508 := calc
    _ = ∏ p ∈ ((U ∪ V) ∪ W) ∪ Z, p := by
      rw [Finset.prod_union hUVWZ, Finset.prod_union hUVW, Finset.prod_union hUV]
    _ ≤ _ := core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine
      ((U ∪ V) ∪ W ∪ Z)
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hU hV) hW) hZ)
  have hYLe : Y ≤ (11 : ℕ) ^ e := by
    have hYPos : 0 < Y := (hP Y hYP).1.pos
    omega
  have hPower {v a D : ℕ} (hv : v < Y)
      (hForm : v + 1 = 2 ^ w v * 11 ^ a * D * L v) : a ≤ e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    have hDvd : (11 : ℕ) ^ a ∣ v + 1 :=
      ⟨2 ^ w v * D * L v, by rw [hForm]; ac_rfl⟩
    exact (Nat.le_of_dvd (Nat.succ_pos v) hDvd).trans (hv.trans_le hYLe)
  change r + 1 = 2 ^ w r * 11 ^ j * D * L r at hRShape
  change s + 1 = 2 ^ w s * 11 ^ k * F * L s at hSShape
  change t + 1 = 2 ^ w t * 11 ^ l * J * L t at hTShape
  have hYForm : Y + 1 = 2 * A * L Y := by
    simpa only [hYWeight, hi, pow_one, pow_zero, mul_one, A, L] using hYShape
  have hRaw : 244 * A * L Y = (11 : ℕ) ^ e + 123 := calc
    _ = 122 * (2 * A * L Y) := by ring
    _ = 122 * (Y + 1) := congrArg (122 * ·) hYForm.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hYRaw]; omega
  exact ⟨A, D, F, J, j, k, l, hPos hU, hPos hV, hPos hW, hPos hZ, hJoint,
    hPower hr hRShape, hPower hs hSShape, hPower ht hTShape,
    hRaw, hRShape, hSShape, hTShape⟩

#print axioms core45_nine_four_successor_cofactors

end OMA.Erdos1052Z11NineFourSuccessorCofactors
