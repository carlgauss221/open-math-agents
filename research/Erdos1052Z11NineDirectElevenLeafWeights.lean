import Erdos1052Z11NineFourElevenPowerOfJointSupport
import Erdos1052Z11NineSophieCompanionCofactors
import Erdos1052Z11NineDirectElevenSmallBinary
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineDirectElevenLeafWeights

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineDirectElevenSmallBinary (two_direct_eleven_split_leaf_weights)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

private theorem two_leaf_binary_budget {T G : Finset ℕ} {w : ℕ → ℕ} {m r s : ℕ}
    (hGT : G ⊆ T) (hNine : G.card = 9) (hr : r ∈ G) (hs : s ∈ G) (hrs : r ≠ s)
    (hWeight : ∀ x ∈ G, 1 ≤ w x) (hBalance : m = (∑ x ∈ T, w x) + 379) :
    w r + w s + 386 ≤ m := by
  have hPair : ({r, s} : Finset ℕ) ⊆ G :=
    Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr hs⟩
  have hPairCard : ({r, s} : Finset ℕ).card = 2 :=
    Finset.card_eq_two.mpr ⟨r, s, hrs, rfl⟩
  have hOtherCard : (G \ ({r, s} : Finset ℕ)).card = 7 := by
    rw [Finset.card_sdiff_of_subset hPair, hNine, hPairCard]
  have hOtherWeight : 7 ≤ ∑ x ∈ G \ ({r, s} : Finset ℕ), w x := calc
    _ = ∑ _x ∈ G \ ({r, s} : Finset ℕ), (1 : ℕ) := by simp [hOtherCard]
    _ ≤ _ := Finset.sum_le_sum fun x hx => hWeight x (Finset.mem_sdiff.mp hx).1
  have hSplit : (∑ x ∈ G \ ({r, s} : Finset ℕ), w x) + (w r + w s) = ∑ x ∈ G, w x := by
    simpa only [Finset.sum_pair hrs] using (Finset.sum_sdiff (f := w) hPair)
  have hTotal : (∑ x ∈ G, w x) ≤ ∑ x ∈ T, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hGT (fun _ _ _ => Nat.zero_le _)
  omega

/-- Joint ordinary cofactors and exact successor powers for the two terminal eleven leaves. -/
theorem core45_nine_direct_eleven_leaf_cofactors {n b r s : ℕ}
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
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    let w (x : ℕ) := padicValNat 2 (x + 1)
    let j (x : ℕ) := padicValNat 11 (x + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → Y ∈ G → r ≠ s →
      C Y = {r, s} → C r = ∅ → C s = ∅ →
      0 < r ∧ 0 < s ∧
      ∃ A D F : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 508 ∧
        244 * A * r * s = 11 ^ e + 123 ∧
        r + 1 = 2 ^ w r * 11 ^ j r * D ∧ s + 1 = 2 ^ w s * 11 ^ j s * F ∧
        w r + w s + 386 ≤ m ∧ 13094 ≤ e := by
  intro P T G m e Y E C w j hCount hNine hOne hYG hrs hCY hCr hCs
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change e % 4 = 2 at he4
  have heLo : 13094 ≤ e := core45_nine_single_eleven_exp_ge_13094
    h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨hPrime, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans Finset.sdiff_subset
  have hYP : Y ∈ P := hGP hYG
  obtain ⟨hYPrime, hYTwo⟩ := hPrime Y hYP
  have hrC : r ∈ C Y := hCY.symm ▸ Finset.mem_insert_self r ({s} : Finset ℕ)
  have hsC : s ∈ C Y := hCY.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrC
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsC
  have hChildLt {x : ℕ} (hx : x ∈ C Y) : x < Y := by
    obtain ⟨hxG, hxDvd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxPrime, hxTwo⟩ := hPrime x (hGP hxG)
    have hTwice := two_mul_le hxPrime hxTwo hYPrime hYTwo hxDvd
    have hxLo := hxPrime.two_le
    omega
  have hYOut : Y ∉ ({r, s} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hChildLt hrC).ne', (hChildLt hsC).ne'⟩
  have hrOut : r ∉ ({s} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hrs
  let I : Finset ℕ := {Y, r, s}
  have hI : I ⊆ G := Finset.insert_subset_iff.mpr
    ⟨hYG, Finset.insert_subset_iff.mpr ⟨hrG, Finset.singleton_subset_iff.mpr hsG⟩⟩
  have hYI : Y ∈ I := Finset.mem_insert_self _ _
  have hrI : r ∈ I := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hsI : s ∈ I := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self s))
  obtain ⟨ell, U, hEach, hJointCap⟩ := core45_nine_joint_successor_support
    h hS hm4 he4 hb hCore hCount hNine hI
  let A := ∏ d ∈ U Y, d
  let D := ∏ d ∈ U r, d
  let F := ∏ d ∈ U s, d
  have hCap : A * D * F ≤ 10 ^ 508 := by
    simpa only [I, Finset.prod_insert hYOut, Finset.prod_insert hrOut, Finset.prod_singleton,
      A, D, F, Nat.mul_assoc] using hJointCap
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hDvdEleven {x : ℕ} (hxP : x ∈ P) : ¬ 11 ∣ x := by
    intro hDvd
    have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (hPrime x hxP).1).mp hDvd
    exact (Finset.mem_filter.mp hxP).2 (Finset.mem_singleton.mpr hEq.symm)
  have hNoEleven {x : ℕ} (hxI : x ∈ I) : ¬ 11 ∣ ∏ d ∈ U x, d := by
    apply (by decide : Nat.Prime 11).prime.not_dvd_finsetProd
    exact fun d hd => hDvdEleven (hFreeSmall ((hEach x hxI).1 hd))
  have hPositive {x : ℕ} (hxI : x ∈ I) : 0 < ∏ d ∈ U x, d :=
    Finset.prod_pos fun d hd => (hPrime d (hFreeSmall ((hEach x hxI).1 hd))).1.pos
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  have hYWeight : w Y = 1 := binary_weight_of_even_seed (a := 11) (j := e)
    hYPrime hYTwo (by omega) (by simpa only [Nat.add_comm] using hYSeed)
  have hYEleven : ¬ (11 : ℕ) ∣ Y + 1 := by
    intro hd
    have hScaled := hd.mul_left 122
    rw [Nat.mul_add, Nat.mul_one, hYRaw] at hScaled
    have hDvd : (11 : ℕ) ∣ 11 ^ e + 123 := by
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hEleven : (11 : ℕ) ∣ 11 ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ (11 : ℕ) ∣ 123) ((Nat.dvd_add_iff_right hEleven).mpr hDvd)
  have hYForm : Y + 1 = 2 ^ w Y * 11 ^ ell Y * A * (∏ q ∈ C Y, q) := (hEach Y hYI).2.2
  have hYJZero : ell Y = 0 := by
    by_contra hNZ
    have hPow : (11 : ℕ) ∣ 11 ^ ell Y := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ ell Y by omega))
    apply hYEleven
    rw [hYForm]
    exact ((hPow.mul_left _).mul_right _).mul_right _
  have hYLinear : Y + 1 = 2 * A * r * s := by
    simpa only [hYWeight, hYJZero, pow_one, pow_zero, mul_one, hCY, Finset.prod_pair hrs,
      Nat.mul_assoc] using hYForm
  have hRaw : 244 * A * r * s = (11 : ℕ) ^ e + 123 := raw_eleven_product he4 hYLinear
  have hrShape : r + 1 = 2 ^ w r * 11 ^ ell r * D * (∏ q ∈ C r, q) := (hEach r hrI).2.2
  have hsShape : s + 1 = 2 ^ w s * 11 ^ ell s * F * (∏ q ∈ C s, q) := (hEach s hsI).2.2
  rw [hCr, Finset.prod_empty, mul_one] at hrShape
  rw [hCs, Finset.prod_empty, mul_one] at hsShape
  have hrJ : j r = ell r := exact_eleven_weight (a := w r) (L := 1)
    (by simpa only [mul_one] using hrShape) (hNoEleven hrI) (by decide)
  have hsJ : j s = ell s := exact_eleven_weight (a := w s) (L := 1)
    (by simpa only [mul_one] using hsShape) (hNoEleven hsI) (by decide)
  rw [← hrJ] at hrShape
  rw [← hsJ] at hsShape
  have hWeight (x : ℕ) (hx : x ∈ G) : 1 ≤ w x := by
    obtain ⟨hxPrime, hxTwo⟩ := hPrime x (hGP hx)
    have hxOdd := Nat.odd_iff.mp (hxPrime.odd_of_ne_two hxTwo)
    have hxDvd : 2 ∣ x + 1 := by omega
    change 1 ≤ padicValNat 2 (x + 1)
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero x)).mp hxDvd
  have hTotal : m = (∑ x ∈ T, w x) + 379 :=
    exterior_binary_weight hPrime hBalance hm4 he4 hb hCoreP
  have hBudget := two_leaf_binary_budget hGT hNine hrG hsG hrs hWeight hTotal
  exact ⟨(hPrime r (hGP hrG)).1.pos, (hPrime s (hGP hsG)).1.pos,
    A, D, F, hPositive hYI, hPositive hrI, hPositive hsI,
    hCap, hRaw, hrShape, hsShape, hBudget, heLo⟩

/-- The two direct eleven leaves supply both low weights, and their low weights
occur on opposite leaves when the available binary weight is small. -/
theorem core45_nine_direct_eleven_leaf_weights {n b r s : ℕ}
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
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    let w (x : ℕ) := padicValNat 2 (x + 1)
    let j (x : ℕ) := padicValNat 11 (x + 1)
    let separated := (w r ≤ 1709 ∧ 490 < j r ∧ 1709 < w s ∧ j s ≤ 490) ∨
      (w s ≤ 1709 ∧ 490 < j s ∧ 1709 < w r ∧ j r ≤ 490)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → Y ∈ G → r ≠ s →
      C Y = {r, s} → C r = ∅ → C s = ∅ → e ≤ 96366 →
      (w r ≤ 1709 ∨ w s ≤ 1709) ∧ (j r ≤ 490 ∨ j s ≤ 490) ∧
        (w r + w s < 36808 → separated) ∧ (m < 37194 → separated) := by
  intro P T G m e Y E C w j separated hCount hNine hOne hYG hrs hCY hCr hCs heHi
  obtain ⟨hr, hs, A, D, F, hA, hD, hF, hCap, hRaw, hR, hS', hBudget, heLo⟩ :=
    core45_nine_direct_eleven_leaf_cofactors h hS hm4 he4 hb hCore
      hCount hNine hOne hYG hrs hCY hCr hCs
  obtain ⟨hBinary, hEleven, hSeparate⟩ :=
    two_direct_eleven_split_leaf_weights hr hs hA hD hF hCap heLo heHi he4 hRaw hR hS'
  exact ⟨hBinary, hEleven, hSeparate, fun hm => hSeparate (by omega)⟩

#print axioms core45_nine_direct_eleven_leaf_cofactors
#print axioms core45_nine_direct_eleven_leaf_weights

end OMA.Erdos1052Z11NineDirectElevenLeafWeights
