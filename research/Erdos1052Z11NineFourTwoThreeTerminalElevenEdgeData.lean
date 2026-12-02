import Erdos1052Z11NineTwoElevenJointSuccessorData
import Erdos1052Z11NineSmallSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourTwoThreeTerminalElevenEdgeData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 16000

/-- The eleven parent's child is terminal when the third large edge starts
at a binary factor or at the first child of the binary side. -/
theorem core45_nine_four_two_three_terminal_eleven_edge_data {n b x y z r s t a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → x ∈ B → (a ∈ B ∨ a = s) → E = {y, z} → y ≠ z →
    N = {r, s, t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
      ∃ cf : ℕ → ℕ,
        (∀ p ∈ G, 0 < cf p) ∧ (∏ p ∈ G, cf p) ≤ 10 ^ 508 ∧
        (∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q) ∧
        (∀ p ∈ B, w p = 1) ∧ 0 < y ∧ 0 < z ∧ 0 < r ∧
        y + 1 = 2 * 11 ^ j y * cf y * r ∧ z + 1 = 2 * 11 ^ j z * cf z ∧
        r + 1 = 2 ^ w r * 11 ^ j r * cf r ∧ 122 * (y * z) = 1 + 11 ^ e ∧
        j y ≤ e ∧ j z ≤ e ∧ e ≤ 379078 ∧
        m ≤ 1258 + w r + w s + w t ∧ w r + 385 ≤ m := by
  intro P T G m e B E N C w j hCount hNine hxB haKind hESet hyz hNSet hrs hrt hst hEdges
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hyG := hEG hyE
  have hzG := hEG hzE
  have hrG := hNG hrN
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1)
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hNeBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq.symm ▸ hq)
  have hNeBN {p q : ℕ} (hp : p ∈ B) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBN hp (heq.symm ▸ hq)
  have hNeEN {p q : ℕ} (hp : p ∈ E) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hEN hp (heq.symm ▸ hq)
  have hThirdNotEleven {p : ℕ} (hp : p ∈ E) : p ≠ a :=
    haKind.elim (fun haB => (hNeBE haB hp).symm) (fun has => has.symm ▸ hNeEN hp hsN)
  have hrNotThird : r ≠ a :=
    haKind.elim (fun haB => (hNeBN haB hrN).symm) (fun has => has.symm ▸ hrs)
  have hCy : C y = {r} := by
    rw [hEdges y hyG, if_neg (hNeBE hxB hyE).symm, if_pos rfl,
      if_neg (hThirdNotEleven hyE), Finset.empty_union, Finset.union_empty]
  have hCz : C z = ∅ := by
    rw [hEdges z hzG, if_neg (hNeBE hxB hzE).symm, if_neg hyz.symm,
      if_neg (hThirdNotEleven hzE), Finset.empty_union, Finset.empty_union]
  have hCr : C r = ∅ := by
    rw [hEdges r hrG, if_neg (hNeBN hxB hrN).symm, if_neg (hNeEN hyE hrN).symm,
      if_neg hrNotThird, Finset.empty_union, Finset.empty_union]
  have hrNot : r ∉ ({s,t} : Finset ℕ) := by simp [hrs, hrt]
  have hNCard : N.card = 3 := by rw [hNSet, Finset.card_insert_of_notMem hrNot, Finset.card_pair hst]
  have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
  change (∑ p ∈ S, w p) ≤ 873 at hSmall
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hNCard, hNSet, Finset.sum_insert hrNot, Finset.sum_pair hst] at hSplit
  have hmBudget : m ≤ 1258 + w r + w s + w t := by omega
  have hwBudget : w r + 385 ≤ m := by omega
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
  have hwBinary (p : ℕ) (hpB : p ∈ B) : w p = 1 := by
    have hRawDvd : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (hBG hpB))
    exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hRawDvd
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
  have hECard : E.card = 2 := by rw [hESet, Finset.card_pair hyz]
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hECard] at heBound
  have heHi : e ≤ 379078 := heBound
  have hPos {p : ℕ} (hpG : p ∈ G) : 0 < p := (hPrime p (hGP hpG)).1.pos
  exact ⟨cf, hPositive, hJoint, hShape, hwBinary, hPos hyG, hPos hzG, hPos hrG,
    hyShape, hzShape, hrShape, hRaw, hjBound hyG, hjBound hzG, heHi, hmBudget, hwBudget⟩

#print axioms core45_nine_four_two_three_terminal_eleven_edge_data

end OMA.Erdos1052Z11NineFourTwoThreeTerminalElevenEdgeData
