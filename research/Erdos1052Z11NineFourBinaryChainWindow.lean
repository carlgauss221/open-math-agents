import Erdos1052Z11NineFourTwoDirectElevenBounds
import Erdos1052Z11NineSophieSingletonChainData
import Erdos1052Z11NineSophieSingletonChainArithmetic
import Erdos1052Z11NineSophieSingletonChainJointCut
import Erdos1052Z11NineSophieSingletonChainResidues
import Erdos1052Z11NineSophieEarlySingletonResidues
import Erdos1052Z11NineFourElevenPowerOfJointSupport
import Erdos1052Z11NineRawSophieBinaryResidue
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourBinaryChainWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
  (extendedBinaryCandidates core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineSophieSingletonChainData
open OMA.Erdos1052Z11NineSophieSingletonChainArithmetic
open OMA.Erdos1052Z11NineSophieSingletonChainJointCut
open OMA.Erdos1052Z11NineSophieSingletonChainResidues
open OMA.Erdos1052Z11NineFourElevenPowerOfJointSupport
open OMA.Erdos1052Z11NineRawSophieBinaryResidue (raw_sophie_binary_residue)
open OMA.Erdos1052Z11NineSophieEarlySingletonResidues (sophie_early_singleton_residue_gap)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineFourTwoDirectElevenBounds (core45_nine_four_two_direct_eleven_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- Sharing the ordinary cofactor budget of the eleven leaves and the binary
chain puts the binary half-index in a finite interval with a prime Sophie block. -/
theorem core45_nine_four_binary_chain_window {n b r s p t v : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ a, a.Prime ∧ a ≠ 2 ∧ a ^ 2 ∣ n ↔ a = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun a => 10 ^ 45 < a)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let u := m / 2
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun a => a ∣ X)
    let E := G.filter (fun a => a ∣ Y)
    let N := G.filter (fun a => ¬ a ∣ 2 ^ m + 1 ∧ ¬ a ∣ 1 + 11 ^ e)
    let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → E.card = 1 → B.card = 4 → N.card = 4 →
      N = {r,s,t,v} → r ≠ s → r ≠ t → r ≠ v → s ≠ t → s ≠ v → t ≠ v →
      Y ∈ G → C Y = {r,s} → C r = ∅ → C s = ∅ →
      p ∈ B → C p = {t} → C t = {v} → C v = ∅ →
      (∀ a ∈ B, a ≠ p → C a = ∅) →
      12720 ≤ u ∧ u ≤ 15459 ∧ u ∈ extendedBinaryCandidates ∧
        ∃ sign : Bool, Q sign = p ∧ (Q sign).Prime := by
  intro P T G m e u X Y B E N C Q hCount hNine hOne hFourB hFourN hN hrs hrt hrv hst hsv htv
    hYG hCY hCr hCs hpB hCp hCt hCv hOthers
  let w (a : ℕ) := padicValNat 2 (a + 1)
  let qY := w r + w s
  let qB := w t + w v
  let U := T.filter (fun a => a ≤ 10 ^ 45)
  have hmLo := (core45_nine_four_two_direct_eleven_bounds h hS hm4 he4 hb hCore
    hCount hNine hOne hFourN hrs hCY hCr hCs).1
  change 19646 ≤ m at hmLo
  change m % 4 = 2 at hm4
  have hmEq : 2 * u = m := by dsimp only [u]; omega
  have huLo : 9823 ≤ u := by omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  have huHi : u ≤ 106835 := by omega
  have hIndex : u ∈ extendedBinaryCandidates :=
    core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have heLo : 13094 ≤ e := core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore
    hCount hNine hOne
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ a ∈ U, w a) + (G.card - N.card) + (∑ a ∈ N, w a) + 379 at hSplit
  have hrNot : r ∉ ({s,t,v} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hrs, hrt, hrv, or_self, not_false_eq_true]
  have hsNot : s ∉ ({t,v} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hst, hsv, or_self, not_false_eq_true]
  rw [hNine, hFourN, hN, Finset.sum_insert hrNot, Finset.sum_insert hsNot, Finset.sum_pair htv]
    at hSplit
  have hBudget : qY + qB ≤ 2 * u - 384 := by dsimp only [qY, qB]; omega

  have hrN : r ∈ N := by rw [hN]; exact Finset.mem_insert_self _ _
  have hsN : s ∈ N := by rw [hN]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htN : t ∈ N := by
    rw [hN]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hvN : v ∈ N := by
    rw [hN]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hpRaw : p ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hpB).2.trans
    (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hYRaw : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYne {a : ℕ} (ha : a ∈ N) : Y ≠ a := by
    intro hEq
    exact (Finset.mem_filter.mp ha).2.2 (hEq ▸ hYRaw)
  have hpNe {a : ℕ} (ha : a ∈ N) : p ≠ a := by
    intro hEq
    exact (Finset.mem_filter.mp ha).2.1 (hEq ▸ hpRaw)
  have hYp : Y ≠ p := by
    intro hEq
    have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hpX : p ∣ X := (Finset.mem_filter.mp hpB).2
    have hpY : p ∣ Y := hEq.symm ▸ dvd_refl p
    have hpOne : p ∣ 1 := hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hpX hpY
    have hpLarge : 10 ^ 45 < p := (Finset.mem_filter.mp (hBG hpB)).2
    have hpEq := Nat.dvd_one.mp hpOne
    exact (Nat.not_lt_of_ge (by decide : 1 ≤ (10 : ℕ)^45)) (hpEq ▸ hpLarge)
  let I : Finset ℕ := {Y,r,s,p,t,v}
  have hI : I ⊆ G := Finset.insert_subset hYG (Finset.insert_subset (hNG hrN)
    (Finset.insert_subset (hNG hsN) (Finset.insert_subset (hBG hpB)
    (Finset.insert_subset (hNG htN) (Finset.singleton_subset_iff.mpr (hNG hvN))))))
  obtain ⟨j, D, hShape, hCap⟩ := core45_nine_joint_successor_support h hS hm4 he4 hb hCore
    hCount hNine hI
  have hForm (a : ℕ) (ha : a ∈ I) : a + 1 = 2 ^ w a * 11 ^ j a * (∏ q ∈ D a, q) *
      (∏ q ∈ C a, q) := (hShape a ha).2.2
  have hYI : Y ∈ I := by simp only [I, Finset.mem_insert, Finset.mem_singleton, true_or]
  have hrI : r ∈ I := by simp only [I, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hsI : s ∈ I := by simp only [I, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hpI : p ∈ I := by simp only [I, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have htI : t ∈ I := by simp only [I, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hvI : v ∈ I := by simp only [I, Finset.mem_insert, Finset.mem_singleton, or_true]
  let L (a : ℕ) := ∏ q ∈ D a, q
  let CY := L Y * L r * L s
  let CB := L p * L t * L v
  have hJoint : CY * CB ≤ 10 ^ 508 := by
    have hOutY : Y ∉ ({r,s,p,t,v} : Finset ℕ) := by simp [hYne hrN, hYne hsN, hYp, hYne htN, hYne hvN]
    have hOutR : r ∉ ({s,p,t,v} : Finset ℕ) := by simp [hrs, (hpNe hrN).symm, hrt, hrv]
    have hOutS : s ∉ ({p,t,v} : Finset ℕ) := by simp [(hpNe hsN).symm, hst, hsv]
    have hOutP : p ∉ ({t,v} : Finset ℕ) := by simp [hpNe htN, hpNe hvN]
    change (∏ a ∈ I, L a) ≤ 10 ^ 508 at hCap
    simpa only [I, Finset.prod_insert hOutY, Finset.prod_insert hOutR, Finset.prod_insert hOutS,
      Finset.prod_insert hOutP, Finset.prod_pair htv, CY, CB, Nat.mul_assoc] using hCap
  have hPG : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpMember := Finset.mem_of_mem_filter _ (hPG (hBG hpB))
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpMember)
  have hpTwo : p ≠ 2 := (Finset.mem_erase.mp hpMember).1
  have hpW : w p = 1 := binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpRaw
  obtain ⟨sign, hQ, hQPrime, hpLow⟩ := core45_nine_sophie_singleton_of_unique_supplier
    h hS hm4 he4 hb hCore hCount hNine hFourB (show 8314 ≤ m by omega) hpB hOthers
  change Q sign = p at hQ
  let R := if sign then sophiePlus u else sophieMinus u
  obtain ⟨c, hc, hR⟩ := raw_sophie_block_scale huOdd sign
  change R = c * Q sign at hR
  rw [hQ] at hR
  have hSize : (2 : ℕ) ^ (u - 1) ≤ R := by
    have hPow : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ (u - 1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hTwice : (2 : ℕ) ^ u = 2 * 2 ^ (u - 1) := by
      nth_rw 1 [show u = 1 + (u - 1) by omega]
      rw [pow_add, pow_one]
    cases sign
    · change 2 ^ (u - 1) ≤ 2 ^ u + 1 - 2 ^ ((u + 1) / 2)
      apply Nat.le_sub_of_add_le
      rw [hTwice, two_mul]
      exact (Nat.add_le_add_left hPow _).trans (Nat.le_succ _)
    · change 2 ^ (u - 1) ≤ 2 ^ u + 1 + 2 ^ ((u + 1) / 2)
      rw [hTwice, two_mul]
      exact (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans (Nat.le_add_right _ _))
  obtain ⟨hj, hD, hF, hJ, hpForm, htForm, hvForm⟩ := sophie_singleton_chain_forms_of_joint_support
    j D C hpI htI hvI hpW hpLow hCp hCt hCv hForm
  have hCB : 0 < CB := Nat.mul_pos (Nat.mul_pos hD hF) hJ
  have hCYCap : CY ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hCB).trans hJoint
  have hvLarge : 10 ^ 45 < v := (Finset.mem_filter.mp (hNG hvN)).2
  have hvPos : 0 < v := Nat.zero_lt_of_lt hvLarge
  have hLowGap := sophie_early_singleton_residue_gap (show 4157 ≤ u by omega) huHi huOdd sign
  have hLowBinary : R % 2 ^ 1711 = 1 := raw_sophie_binary_residue (by decide) (by omega) sign
  have hGap : R % 11 ^ 1500 + 10 ^ 1547 < 11 ^ 1500 :=
    sophie_singleton_chain_residue_upper huLo huHi huOdd sign
  have hPos (a : ℕ) (ha : a ∈ I) : 0 < L a := by
    have hEq := hForm a ha
    change a + 1 = 2 ^ w a * 11 ^ j a * L a * (∏ q ∈ C a, q) at hEq
    exact Nat.pos_of_ne_zero fun hz =>
      Nat.succ_ne_zero a (by simpa only [hz, mul_zero, zero_mul] using hEq)
  have hCYPos : 0 < CY := Nat.mul_pos (Nat.mul_pos (hPos _ hYI) (hPos _ hrI)) (hPos _ hsI)
  have hCBCap : CB ≤ 10 ^ 508 := (Nat.le_mul_of_pos_left CB hCYPos).trans hJoint
  have hRBound : R ≤ 10 * CB * 11 ^ 2000 * 2 ^ qB :=
    sophie_singleton_chain_size huLo hR hc hSize hj hD hF hJ hvPos hCBCap
      hpForm htForm hvForm hLowGap hLowBinary hGap
  have hSubset : ({Y,r,s} : Finset ℕ) ⊆ I :=
    Finset.insert_subset hYI (Finset.insert_subset hrI (Finset.singleton_subset_iff.mpr hsI))
  have hePower : (11 : ℕ) ^ e < (244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980 :=
    core45_nine_four_eleven_power_of_joint_support (I := I) (j := j) (D := D)
      h hS hm4 he4 hb hCore hCount hNine hOne hYG hrs hSubset hCY hCr hCs hShape hCYCap
  have huLower : 12720 ≤ u := sophie_singleton_chain_joint_cut
    (by omega : 19646 ≤ 2 * u) heLo hBudget hJoint hSize hePower hRBound
  have huUpper : u ≤ 15459 := by
    have hHighBinary : R % 2 ^ 5140 = 1 := raw_sophie_binary_residue (by decide) (by omega) sign
    exact sophie_singleton_chain_half_index_le_15459 huLo hR hc hSize hj hD hF hJ hvPos hCBCap
      hpForm htForm hvForm hLowGap hLowBinary hGap hHighBinary
  exact ⟨huLower, huUpper, hIndex, sign, hQ, hQPrime⟩

#print axioms core45_nine_four_binary_chain_window

end OMA.Erdos1052Z11NineFourBinaryChainWindow
