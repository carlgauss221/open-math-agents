import Erdos1052Z11NineBothSeedsSupplyLarge
import Erdos1052Z11NineJointCofactorData
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty
import Erdos1052Z11FarElevenWeightBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenJointSuccessorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- Two large eleven factors and two large nonseeds give one direct
supplier in each seed, with exact successor powers and a common
cofactor budget on all nine large exteriors. -/
theorem core45_nine_two_eleven_joint_successor_data {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 →
      ∃ (x y z r : ℕ) (cf : ℕ → ℕ),
        x ∈ B ∧ (C x).Nonempty ∧ y ∈ E ∧ z ∈ E ∧ r ∈ N ∧ y ≠ z ∧
        (∀ p ∈ G, 0 < cf p) ∧ (∏ p ∈ G, cf p) ≤ 10 ^ 508 ∧
        (∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q) ∧
        (∀ p ∈ B, p ≠ x → C p = ∅) ∧
        m ≤ 1264 + m / 4 + w r ∧ w r ≤ m ∧ j y ≤ e ∧ j z ≤ e ∧ e ≤ 379078 ∧
        122 * (y * z) = 1 + 11 ^ e ∧
        y + 1 = 2 * 11 ^ j y * cf y * r ∧
        z + 1 = 2 * 11 ^ j z * cf z ∧
        r + 1 = 2 ^ w r * 11 ^ j r * cf r := by
  intro P T G m e X Y B E N C w j hCount hNine hE hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨x, hxB, y, hyE, r, s, hNSet, hrs, hxy, hEdges, _, hmBound, _⟩ :=
    core45_nine_two_nonseeds_direct_seed_sources h hS hm4 he4 hb hCore hCount hNine hN
  change x ∈ B at hxB
  change y ∈ E at hyE
  change N = {r,s} at hNSet
  change ∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅ at hEdges
  change m ≤ 1264 + m / 4 + w r at hmBound
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self r {s}
  have hErased : (E.erase y).card = 1 := by rw [Finset.card_erase_of_mem hyE, hE]
  obtain ⟨z, hErase⟩ := Finset.card_eq_one.mp hErased
  have hzErased : z ∈ E.erase y := hErase.symm ▸ Finset.mem_singleton_self z
  obtain ⟨hzy, hzE⟩ := Finset.mem_erase.mp hzErased
  have hyz : y ≠ z := hzy.symm
  have hESet : E = {y, z} := by rw [← Finset.insert_erase hyE, hErase]
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hzG : z ∈ G := Finset.mem_of_mem_filter _ hzE
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition (fun a ha => (hPrime a (hGP ha)).1)
      (fun a ha => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp ha).2)
      hm4 he4 hCoprime
  obtain ⟨_, hBE, hBN, hEN⟩ := hParts
  have hxz : x ≠ z := fun hEq => Finset.disjoint_left.mp hBE hxB (hEq.symm ▸ hzE)
  have hxr : x ≠ r := fun hEq => Finset.disjoint_left.mp hBN hxB (hEq.symm ▸ hrN)
  have hyr : y ≠ r := fun hEq => Finset.disjoint_left.mp hEN hyE (hEq.symm ▸ hrN)
  have hxNonempty : (C x).Nonempty := by
    rw [hEdges x (hBG hxB), if_pos rfl]
    exact Finset.singleton_nonempty s
  have hCy : C y = {r} := by simpa only [hxy.symm, if_false, if_true] using hEdges y hyG
  have hCz : C z = ∅ := by simpa only [hxz.symm, hzy, if_false] using hEdges z hzG
  have hCr : C r = ∅ := by simpa only [hxr.symm, hyr.symm, if_false] using hEdges r hrG
  have hBClean (p : ℕ) (hpB : p ∈ B) (hpx : p ≠ x) : C p = ∅ := by
    have hpy : p ≠ y := fun hEq => Finset.disjoint_left.mp hBE hpB (hEq.symm ▸ hyE)
    simpa only [hpx, hpy, if_false] using hEdges p (hBG hpB)
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYDvd : Y ∣ 1 + 11 ^ e := by
    rw [← hYRaw]
    exact dvd_mul_left Y 122
  have hEProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  rw [hESet, Finset.prod_pair hyz] at hEProd
  have hRaw : 122 * (y * z) = 1 + 11 ^ e := by rw [hEProd, hYRaw]
  obtain ⟨cf, hPositive, hJoint, hShape⟩ :=
    core45_nine_joint_cofactor_data h hS hm4 he4 hb hCore hCount hNine
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hwEleven {p : ℕ} (hpE : p ∈ E) : w p = 1 := by
    have hpP := hGP (Finset.mem_of_mem_filter _ hpE)
    have hRawDvd : p ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hpE).2.trans hYDvd
    exact binary_weight_of_even_seed (a := 11) (j := e)
      (hPrime p hpP).1 (hPrime p hpP).2 (by omega)
      (by simpa only [Nat.add_comm] using hRawDvd)
  have hyShape : y + 1 = 2 * 11 ^ j y * cf y * r := by
    simpa only [hwEleven hyE, pow_one, hCy, Finset.prod_singleton] using hShape y hyG
  have hzShape : z + 1 = 2 * 11 ^ j z * cf z := by
    simpa only [hwEleven hzE, pow_one, hCz, Finset.prod_empty, mul_one] using hShape z hzG
  have hrShape : r + 1 = 2 ^ w r * 11 ^ j r * cf r := by
    simpa only [hCr, Finset.prod_empty, mul_one] using hShape r hrG
  have hBudget11 : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hjBound {p : ℕ} (hpG : p ∈ G) : j p ≤ e := by
    rw [hBudget11]
    exact Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (hGP hpG)
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hN, hNSet, Finset.sum_pair hrs] at hSplit
  have hwHi : w r ≤ m := by omega
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hE] at heBound
  have heHi : e ≤ 379078 := heBound
  exact ⟨x, y, z, r, cf, hxB, hxNonempty, hyE, hzE, hrN, hyz, hPositive, hJoint, hShape,
    hBClean, hmBound, hwHi, hjBound hyG, hjBound hzG, heHi, hRaw, hyShape, hzShape, hrShape⟩

#print axioms core45_nine_two_eleven_joint_successor_data

end OMA.Erdos1052Z11NineTwoElevenJointSuccessorData
