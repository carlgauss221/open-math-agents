import Erdos1052Z11NineTwoElevenJointSuccessorData
import Erdos1052Z11NineTwoElevenFinalClose
import Erdos1052Z11NineSmallSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenEarlySuccessorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11NineTwoElevenFinalClose (core45_nine_four_binary_allocations)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- The two seed suppliers, their terminal children and the other eleven
factors share the exact successor formulas and cofactor budget. -/
theorem core45_nine_three_eleven_early_successor_data {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 3 → N.card = 2 →
      ∃ (x y z t r s : ℕ) (cf : ℕ → ℕ),
        B.card = 4 ∧ x ∈ B ∧ E = {y,z,t} ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
        N = {r,s} ∧ r ≠ s ∧
        (∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅) ∧
        (∀ p ∈ G, 0 < cf p) ∧ (∏ p ∈ G, cf p) ≤ 10 ^ 508 ∧
        (∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q) ∧
        (∀ p ∈ B, w p = 1) ∧
        x + 1 = 2 * 11 ^ j x * cf x * s ∧ s + 1 = 2 ^ w s * 11 ^ j s * cf s ∧
        122 * (y * z * t) = 1 + 11 ^ e ∧
        y + 1 = 2 * 11 ^ j y * cf y * r ∧ z + 1 = 2 * 11 ^ j z * cf z ∧
        t + 1 = 2 * 11 ^ j t * cf t ∧ r + 1 = 2 ^ w r * 11 ^ j r * cf r ∧
        j t ≤ j z ∧ j y ≤ e ∧ j z ≤ e ∧ j t ≤ e ∧ e ≤ 442210 ∧
        m ≤ 1259 + w r + w s ∧ w r + 386 ≤ m := by
  intro P T G m e X Y B E N C w j hCount hNine hThreeE hTwoN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨x, hxB, y, hyE, r, s, hNSet, hrs, hxy, hEdges, _, _, _⟩ :=
    core45_nine_two_nonseeds_direct_seed_sources h hS hm4 he4 hb hCore hCount hNine hTwoN
  change x ∈ B at hxB
  change y ∈ E at hyE
  change N = {r,s} at hNSet
  change ∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅ at hEdges
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self r {s}
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  have hErasCard : (E.erase y).card = 2 := by rw [Finset.card_erase_of_mem hyE, hThreeE]
  have hOrdered :
      ∃ z t : ℕ, z ∈ E.erase y ∧ t ∈ E.erase y ∧ z ≠ t ∧
        E.erase y = {z,t} ∧ j t ≤ j z := by
    obtain ⟨z, t, hzt, hEras⟩ := Finset.card_eq_two.mp hErasCard
    have hzE : z ∈ E.erase y := hEras.symm ▸ Finset.mem_insert_self _ _
    have htE : t ∈ E.erase y := hEras.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
    rcases le_or_gt (j t) (j z) with hOrder | hOrder
    · exact ⟨z, t, hzE, htE, hzt, hEras, hOrder⟩
    · refine ⟨t, z, htE, hzE, hzt.symm, ?_, hOrder.le⟩
      rw [hEras]
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_comm
  obtain ⟨z, t, hzErase, htErase, hzt, hEras, hOrder⟩ := hOrdered
  obtain ⟨hzy, hzE⟩ := Finset.mem_erase.mp hzErase
  obtain ⟨hty, htE⟩ := Finset.mem_erase.mp htErase
  have hESet : E = {y,z,t} := by rw [← Finset.insert_erase hyE, hEras]
  have hyOut : y ∉ ({z,t} : Finset ℕ) := by simp [hzy.symm, hty.symm]
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hxG : x ∈ G := hBG hxB
  have hyG : y ∈ G := hEG hyE
  have hrG : r ∈ G := hNG hrN
  have hsG : s ∈ G := hNG hsN
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun a ha => (hPrime a (hGP ha)).1)
    (fun a ha => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp ha).2)
    hm4 he4 hCoprime
  have hCx : C x = {s} := by rw [hEdges x hxG, if_pos rfl]
  have hCy : C y = {r} := by simpa only [hxy.symm, if_false, if_true] using hEdges y hyG
  have hCIdle {p : ℕ} (hpE : p ∈ E) (hpy : p ≠ y) : C p = ∅ := by
    have hpx : p ≠ x := fun hEq => Finset.disjoint_left.mp hBE hxB (hEq ▸ hpE)
    simpa only [hpx, hpy, if_false] using hEdges p (hEG hpE)
  have hCNonseed {p : ℕ} (hpN : p ∈ N) : C p = ∅ := by
    have hpx : p ≠ x := fun hEq => Finset.disjoint_left.mp hBN hxB (hEq ▸ hpN)
    have hpy : p ≠ y := fun hEq => Finset.disjoint_left.mp hEN hyE (hEq ▸ hpN)
    simpa only [hpx, hpy, if_false] using hEdges p (hNG hpN)
  have hBinaryAlloc := core45_nine_four_binary_allocations h hS hm4 he4 hb hCore hCount hNine
  change (B.card, E.card, N.card) = (4,2,3) ∨ (B.card, E.card, N.card) = (4,3,2) at hBinaryAlloc
  have hFourB : B.card = 4 := hBinaryAlloc.elim (congrArg Prod.fst) (congrArg Prod.fst)
  have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
  change (∑ p ∈ S, w p) ≤ 873 at hSmall
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hTwoN, hNSet, Finset.sum_pair hrs] at hSplit
  have hmBudget : m ≤ 1259 + w r + w s := by omega
  have hwBudget : w r + 386 ≤ m := by omega
  obtain ⟨_, _, _, heBound, _⟩ :=
    core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hThreeE] at heBound
  have heHi : e ≤ 442210 := heBound
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYDvd : Y ∣ 1 + 11 ^ e := by rw [← hYRaw]; exact dvd_mul_left Y 122
  have hEProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  rw [hESet, Finset.prod_insert hyOut, Finset.prod_pair hzt, ← Nat.mul_assoc] at hEProd
  have hRaw : 122 * (y * z * t) = 1 + 11 ^ e := by rw [hEProd, hYRaw]
  obtain ⟨cf, hPositive, hJoint, hShape⟩ :=
    core45_nine_joint_cofactor_data h hS hm4 he4 hb hCore hCount hNine
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hwBinary (p : ℕ) (hpB : p ∈ B) : w p = 1 := by
    have hRawDvd : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (hBG hpB))
    exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hRawDvd
  have hwEleven {p : ℕ} (hpE : p ∈ E) : w p = 1 := by
    have hpP := hGP (hEG hpE)
    have hRawDvd : p ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hpE).2.trans hYDvd
    exact binary_weight_of_even_seed (a := 11) (j := e)
      (hPrime p hpP).1 (hPrime p hpP).2 (by omega)
      (by simpa only [Nat.add_comm] using hRawDvd)
  have hxShape : x + 1 = 2 * 11 ^ j x * cf x * s := by
    simpa only [hwBinary x hxB, pow_one, hCx, Finset.prod_singleton] using hShape x hxG
  have hyShape : y + 1 = 2 * 11 ^ j y * cf y * r := by
    simpa only [hwEleven hyE, pow_one, hCy, Finset.prod_singleton] using hShape y hyG
  have hIdle {p : ℕ} (hpE : p ∈ E) (hpy : p ≠ y) : p + 1 = 2 * 11 ^ j p * cf p := by
    simpa only [hwEleven hpE, pow_one, hCIdle hpE hpy, Finset.prod_empty, mul_one]
      using hShape p (hEG hpE)
  have hNonseedShape {p : ℕ} (hpN : p ∈ N) : p + 1 = 2 ^ w p * 11 ^ j p * cf p := by
    simpa only [hCNonseed hpN, Finset.prod_empty, mul_one] using hShape p (hNG hpN)
  have hBudget11 : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hjBound {p : ℕ} (hpG : p ∈ G) : j p ≤ e := by
    rw [hBudget11]
    exact Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (hGP hpG)
  exact ⟨x, y, z, t, r, s, cf, hFourB, hxB, hESet, hzy.symm, hty.symm, hzt, hNSet, hrs,
    hEdges, hPositive, hJoint, hShape, hwBinary, hxShape, hNonseedShape hsN,
    hRaw, hyShape, hIdle hzE hzy, hIdle htE hty, hNonseedShape hrN, hOrder,
    hjBound hyG, hjBound (hEG hzE), hjBound (hEG htE), heHi, hmBudget, hwBudget⟩

#print axioms core45_nine_three_eleven_early_successor_data

end OMA.Erdos1052Z11NineThreeElevenEarlySuccessorData
