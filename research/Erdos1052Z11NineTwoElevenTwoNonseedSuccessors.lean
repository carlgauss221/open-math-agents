import Erdos1052Z11NineBothSeedsSupplyLarge
import Erdos1052Z11NineOneNonseedTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedTwoElevenResidues
import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11NineSophieCompanionCofactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenTwoNonseedSuccessors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenResidues (nine_one_nonseed_two_eleven_upper_gap)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenArithmetic (two_eleven_supplier_weights_of_upper_gap)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- With two large nonseeds and two large eleven factors, the direct eleven
supplier has eleven weight two above the binary valuation cutoff. Its
successor, the terminal eleven factor and their cofactors satisfy a common
ordinary cofactor bound. -/
theorem core45_nine_two_eleven_two_nonseed_successors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 → 6354 ≤ m →
      ∃ r y z A D F k l : ℕ,
        0 < r ∧ 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 508 - 1 ∧
        m ≤ 1264 + m / 4 + w r ∧ 3500 ≤ w r ∧ w r ≤ m ∧
        3 ≤ k ∧ k ≤ e ∧ e ≤ 379078 ∧
        122 * (y * z) = 1 + 11 ^ e ∧
        y + 1 = 242 * A * r ∧
        z + 1 = 2 * 11 ^ k * D ∧
        r + 1 = 2 ^ w r * 11 ^ l * F := by
  intro P T G m e E N w hCount hNine hE hN hmLo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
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
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hzG : z ∈ G := Finset.mem_of_mem_filter _ hzE
  obtain ⟨hPrime, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrP := hGP hrG
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition (fun a ha => (hPrime a (hGP ha)).1)
      (fun a ha => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp ha).2)
      hm4 he4 hCoprime
  obtain ⟨_, hBE, hBN, hEN⟩ := hParts
  have hxz : x ≠ z := fun hEq => Finset.disjoint_left.mp hBE hxB (hEq.symm ▸ hzE)
  have hxr : x ≠ r := fun hEq => Finset.disjoint_left.mp hBN hxB (hEq.symm ▸ hrN)
  have hyr : y ≠ r := fun hEq => Finset.disjoint_left.mp hEN hyE (hEq.symm ▸ hrN)
  have hzr : z ≠ r := fun hEq => Finset.disjoint_left.mp hEN hzE (hEq.symm ▸ hrN)
  have hCy : C y = {r} := by simpa only [hxy.symm, if_false, if_true] using hEdges y hyG
  have hCz : C z = ∅ := by simpa only [hxz.symm, hzy, if_false] using hEdges z hzG
  have hCr : C r = ∅ := by simpa only [hxr.symm, hyr.symm, if_false] using hEdges r hrG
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
  have hOrdinary {p q : ℕ} (hp : p ∈ I) (hq : q ∈ U p) : q ∈ P :=
    hFreeSmall ((hEach p hp).1 hq)
  have hNoPrimeCofactor {a p : ℕ} (ha : a.Prime) (haNe : ∀ q ∈ P, q ≠ a) (hp : p ∈ I) :
      ¬ a ∣ ∏ q ∈ U p, q := by
    apply ha.prime.not_dvd_finsetProd
    intro q hq haDvd
    have hqP := hOrdinary hp hq
    exact haNe q hqP ((Nat.prime_dvd_prime_iff_eq ha (hPrime q hqP).1).mp haDvd).symm
  have hNe11 (p : ℕ) (hp : p ∈ P) : p ≠ 11 := fun hEq =>
    (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr hEq)
  have hNo11Cofactor {p : ℕ} (hp : p ∈ I) : ¬ (11 : ℕ) ∣ ∏ q ∈ U p, q :=
    hNoPrimeCofactor (by decide : Nat.Prime 11) hNe11 hp
  have hNo2Cofactor {p : ℕ} (hp : p ∈ I) : ¬ (2 : ℕ) ∣ ∏ q ∈ U p, q :=
    hNoPrimeCofactor Nat.prime_two (fun q hq => (hPrime q hq).2) hp
  have hCapLT : A * D * F < 10 ^ 508 := by
    apply lt_of_le_of_ne hCap
    intro hEq
    have hEven : (2 : ℕ) ∣ 10 ^ 508 := by decide +kernel
    rcases Nat.prime_two.dvd_mul.mp (hEq.symm ▸ hEven : (2 : ℕ) ∣ A * D * F) with hab | hf
    · rcases Nat.prime_two.dvd_mul.mp hab with ha | hd
      · exact (hNo2Cofactor hyI) ha
      · exact (hNo2Cofactor hzI) hd
    · exact (hNo2Cofactor hrI) hf
  have hCapTight : A * D * F ≤ 10 ^ 508 - 1 :=
    Nat.le_sub_of_add_le (Nat.succ_le_of_lt hCapLT)
  have hPositive {p : ℕ} (hp : p ∈ I) : 0 < ∏ q ∈ U p, q :=
    Finset.prod_pos fun q hq => (hPrime q (hOrdinary hp hq)).1.pos
  have hwEleven {p : ℕ} (hpE : p ∈ E) : w p = 1 := by
    have hpP := hGP (Finset.mem_of_mem_filter _ hpE)
    have hRawDvd : p ∣ 1 + 11 ^ e :=
      (Finset.mem_filter.mp hpE).2.trans hYDvd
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
  have hrNo11 : ¬ (11 : ℕ) ∣ r := fun hDvd =>
    hNe11 r hrP ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (hPrime r hrP).1).mp hDvd).symm
  have hjY : j y = ell y := exact_eleven_weight (a := 1) (L := r)
    (by simpa only [pow_one] using hyShape) (hNo11Cofactor hyI) hrNo11
  have hjZ : j z = ell z := exact_eleven_weight (a := 1) (L := 1)
    (by simpa only [pow_one, mul_one] using hzShape) (hNo11Cofactor hzI) (by decide)
  have hjR : j r = ell r := exact_eleven_weight (a := w r) (L := 1)
    (by simpa only [mul_one] using hrShape) (hNo11Cofactor hrI) (by decide)
  rw [← hjY] at hyShape
  rw [← hjZ] at hzShape
  rw [← hjR] at hrShape
  have hBudget11 : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hjBound {p : ℕ} (hpG : p ∈ G) : j p ≤ e := by
    rw [hBudget11]
    exact Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (hGP hpG)
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hN, hNSet, Finset.sum_pair hrs] at hSplit
  have hwHi : w r ≤ m := by omega
  have hwLo : 3500 ≤ w r := by omega
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hE] at heBound
  have heHi : e ≤ 379078 := heBound
  have hCapPair : A * D ≤ 10 ^ 508 :=
    (Nat.le_mul_of_pos_right _ (hPositive hrI)).trans hCap
  have hRDvd : (2 : ℕ) ^ 3500 ∣ r + 1 := (pow_dvd_pow 2 hwLo).trans pow_padicValNat_dvd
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
  exact ⟨r, y, z, A, D, F, j z, j r,
    (hPrime r hrP).1.pos, hPositive hyI, hPositive hzI, hPositive hrI,
    hCapTight, hmBound, hwLo, hwHi, hjZLo, hjBound hzG, heHi, hRaw,
    hyShape, hzShape, hrShape⟩

#print axioms core45_nine_two_eleven_two_nonseed_successors

end OMA.Erdos1052Z11NineTwoElevenTwoNonseedSuccessors
