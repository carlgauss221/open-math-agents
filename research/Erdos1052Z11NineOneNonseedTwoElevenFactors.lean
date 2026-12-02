import Erdos1052Z11NineOneNonseedTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedTwoElevenResidues
import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NineTenLargeSingleNonseed
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11NineSophieCompanionCofactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedTwoElevenFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenResidues (nine_one_nonseed_two_eleven_upper_gap)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenArithmetic (two_eleven_supplier_weights_of_upper_gap)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds
open private free free_data from Erdos1052Z11Core45FarSieveData
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- With one large nonseed and two large eleven factors, the terminal
eleven factor has successor weight at least three and the supplier has
successor weight exactly two. The three cofactors share one budget. -/
theorem core45_nine_one_nonseed_two_eleven_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 1 →
      ∃ r ∈ N, ∃ y z : ℕ,
        N = {r} ∧ E = {y, z} ∧ y ≠ z ∧ r + 1 ≤ y ∧
        C y = {r} ∧ C z = ∅ ∧ C r = ∅ ∧
        3559 ≤ w r ∧ m = 387 + (∑ p ∈ S, w p) + w r ∧
        j y = 2 ∧ 3 ≤ j z ∧ 122 * (y * z) = 1 + 11 ^ e ∧
        ∃ A D F : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 508 ∧
          y + 1 = 2 * 11 ^ 2 * A * r ∧
          z + 1 = 2 * 11 ^ j z * D ∧
          r + 1 = 2 ^ w r * 11 ^ j r * F := by
  intro P T S G m e Y E N C w j hCount hNine hE hN
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, hrN, y, hyE, hOrder, hLink, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hN
  change r ∈ N at hrN
  change y ∈ E at hyE
  have hNSet : N = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrN)
      (by rw [hN, Finset.card_singleton])).symm
  have hErased : (E.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, hE]
  obtain ⟨z, hErase⟩ := Finset.card_eq_one.mp hErased
  have hzErased : z ∈ E.erase y := hErase.symm ▸ Finset.mem_singleton_self z
  obtain ⟨hzy, hzE⟩ := Finset.mem_erase.mp hzErased
  have hyz : y ≠ z := hzy.symm
  have hESet : E = {y, z} := by
    rw [← Finset.insert_erase hyE, hErase]
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hzG : z ∈ G := Finset.mem_of_mem_filter _ hzE
  obtain ⟨hPrime, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrP := hGP hrG
  have hyP := hGP hyG
  have hzP := hGP hzG
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hChildOnly {p q : ℕ} (hpG : p ∈ G) (hqC : q ∈ C p) : q = r := by
    obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hqC
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    have hq11 := (Finset.mem_filter.mp hqP).2
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
      fun hbD => hNoBinary q hqPrime hqTwo hq11 hbD p (hGP hpG) hqDvd,
      fun heD => hNoEleven q hqPrime hqTwo hq11 heD p (hGP hpG) hqDvd⟩
    exact Finset.mem_singleton.mp (hNSet ▸ hqN)
  have hCy : C y = {r} := Finset.Subset.antisymm
    (fun q hq => Finset.mem_singleton.mpr (hChildOnly hyG hq))
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hrG, hLink⟩))
  have hCz : C z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro q hq
    have hEq := hChildOnly hzG hq
    have hRight : r ∣ z + 1 := hEq ▸ (Finset.mem_filter.mp hq).2
    exact hyz (hUnique r (hPrime r hrP).1 (hPrime r hrP).2 (Finset.mem_filter.mp hrP).2
      y hyP z hzP hLink hRight))
  have hCr : C r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro q hq
    have hEq := hChildOnly hrG hq
    have hSelf : r ∣ r + 1 := hEq ▸ (Finset.mem_filter.mp hq).2
    exact (hPrime r hrP).1.ne_one (Nat.dvd_one.mp
      ((Nat.dvd_add_iff_right (dvd_refl r)).mpr hSelf)))
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hEProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  rw [hESet, Finset.prod_pair hyz] at hEProd
  have hRaw : 122 * (y * z) = 1 + 11 ^ e := by rw [hEProd, hYRaw]
  have hyr : y ≠ r := by omega
  have hzr : z ≠ r := by
    intro hEq
    have hrDiv : r ∣ Y := hEq ▸ (Finset.mem_filter.mp hzE).2
    exact (Finset.mem_filter.mp hrN).2.2 (hrDiv.trans (hYRaw ▸ dvd_mul_left Y 122))
  let I : Finset ℕ := {y, z, r}
  have hyOut : y ∉ ({z, r} : Finset ℕ) := by simp [hyz, hyr]
  have hzOut : z ∉ ({r} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hzr
  have hIG : I ⊆ G := Finset.insert_subset hyG
    (Finset.insert_subset hzG (Finset.singleton_subset_iff.mpr hrG))
  have hyI : y ∈ I := by simp [I]
  have hzI : z ∈ I := by simp [I]
  have hrI : r ∈ I := by simp [I]
  obtain ⟨ell, U, hEach, hJoint⟩ := core45_nine_joint_successor_support
    h hS hm4 he4 hb hCore hCount hNine hIG
  let A := ∏ p ∈ U y, p
  let D := ∏ p ∈ U z, p
  let F := ∏ p ∈ U r, p
  have hCap : A * D * F ≤ 10 ^ 508 := by
    simpa only [I, Finset.prod_insert hyOut, Finset.prod_insert hzOut, Finset.prod_singleton,
      A, D, F, Nat.mul_assoc] using hJoint
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hNo11 {p : ℕ} (hp : p ∈ P) : ¬ (11 : ℕ) ∣ p := by
    intro hDiv
    have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (hPrime p hp).1).mp hDiv
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr hEq.symm)
  have hNo11Cofactor {p : ℕ} (hp : p ∈ I) : ¬ (11 : ℕ) ∣ ∏ q ∈ U p, q := by
    apply (by decide : Nat.Prime 11).prime.not_dvd_finsetProd
    exact fun q hq => hNo11 (hFreeSmall ((hEach p hp).1 hq))
  have hPositive {p : ℕ} (hp : p ∈ I) : 0 < ∏ q ∈ U p, q :=
    Finset.prod_pos fun q hq => (hPrime q (hFreeSmall ((hEach p hp).1 hq))).1.pos
  have hwEleven {p : ℕ} (hpE : p ∈ E) : w p = 1 := by
    have hpP := hGP (Finset.mem_of_mem_filter _ hpE)
    have hRawDvd : p ∣ 1 + 11 ^ e :=
      (Finset.mem_filter.mp hpE).2.trans (hYRaw ▸ dvd_mul_left Y 122)
    exact binary_weight_of_even_seed (a := 11) (j := e)
      (hPrime p hpP).1 (hPrime p hpP).2 (by omega)
      (by simpa only [Nat.add_comm] using hRawDvd)
  have hyShape : y + 1 = 2 * 11 ^ ell y * A * r := by
    have hShape : y + 1 = 2 ^ w y * 11 ^ ell y * A * (∏ p ∈ C y, p) :=
      (hEach y hyI).2.2
    simpa only [hwEleven hyE, pow_one, hCy, Finset.prod_singleton] using hShape
  have hzShape : z + 1 = 2 * 11 ^ ell z * D := by
    have hShape : z + 1 = 2 ^ w z * 11 ^ ell z * D * (∏ p ∈ C z, p) :=
      (hEach z hzI).2.2
    simpa only [hwEleven hzE, pow_one, hCz, Finset.prod_empty, mul_one] using hShape
  have hrShape : r + 1 = 2 ^ w r * 11 ^ ell r * F := by
    have hShape : r + 1 = 2 ^ w r * 11 ^ ell r * F * (∏ p ∈ C r, p) :=
      (hEach r hrI).2.2
    simpa only [hCr, Finset.prod_empty, mul_one] using hShape
  have hjY : j y = ell y := exact_eleven_weight (a := 1) (L := r)
    (by simpa only [pow_one] using hyShape) (hNo11Cofactor hyI) (hNo11 hrP)
  have hjZ : j z = ell z := exact_eleven_weight (a := 1) (L := 1)
    (by simpa only [pow_one, mul_one] using hzShape) (hNo11Cofactor hzI) (by decide)
  have hjR : j r = ell r := exact_eleven_weight (a := w r) (L := 1)
    (by simpa only [mul_one] using hrShape) (hNo11Cofactor hrI) (by decide)
  rw [← hjY] at hyShape
  rw [← hjZ] at hzShape
  rw [← hjR] at hrShape
  have hBudget11 : e = ∑ p ∈ P, j p :=
    core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hjBound {p : ℕ} (hpG : p ∈ G) : j p ≤ e := by
    rw [hBudget11]
    exact Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (hGP hpG)
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hN, hNSet, Finset.sum_singleton] at hSplit
  have hBinarySplit : m = 387 + (∑ p ∈ S, w p) + w r := by omega
  obtain ⟨_, _, hSSize, hSProd, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSSize
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSProd
  rw [hNine] at hSSize hSProd
  have hSW : (∑ p ∈ S, w p) ≤ 1060 := by
    have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
      (hPrime p ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)).1.pos
    exact small_successor_sum_le (size := 11) (by omega) hSPos hSProd (by decide +kernel)
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hwBound : 3559 ≤ w r := by omega
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hE] at heBound
  have heHi : e ≤ 379078 := heBound
  have hCapPair : A * D ≤ 10 ^ 508 :=
    (Nat.le_mul_of_pos_right _ (hPositive hrI)).trans hCap
  have hRDvd : (2 : ℕ) ^ 3500 ∣ r + 1 :=
    (pow_dvd_pow 2 (show 3500 ≤ w r by omega)).trans pow_padicValNat_dvd
  obtain ⟨hjZLo, hySquare, hyCube⟩ := two_eleven_supplier_weights_of_upper_gap
    (hPositive hyI) hCapPair (hjBound hyG) (hjBound hzG) hRaw hyShape hzShape hRDvd
    (nine_one_nonseed_two_eleven_upper_gap heHi he4)
  have h11Ne : (11 : ℕ) ≠ 1 := by decide
  have hyJLower : 2 ≤ j y :=
    (Nat.pow_dvd_iff_le_padicValNat h11Ne (Nat.succ_ne_zero y)).mp hySquare
  have hyJUpper : ¬ 3 ≤ j y := fun hLe =>
    hyCube ((Nat.pow_dvd_iff_le_padicValNat h11Ne (Nat.succ_ne_zero y)).mpr hLe)
  have hjExact : j y = 2 := by omega
  rw [hjExact] at hyShape
  exact ⟨r, hrN, y, z, hNSet, hESet, hyz, hOrder, hCy, hCz, hCr, hwBound,
    hBinarySplit, hjExact, hjZLo, hRaw, A, D, F, hPositive hyI, hPositive hzI,
    hPositive hrI, hCap, hyShape, hzShape, hrShape⟩

#print axioms core45_nine_one_nonseed_two_eleven_factors

end OMA.Erdos1052Z11NineOneNonseedTwoElevenFactors
