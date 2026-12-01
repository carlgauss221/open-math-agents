import Erdos1052Z11TwoLargeNonseedDistinctSuppliers
import Erdos1052Z11SixLargeElevenWeightBounds
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11ElevenTerminalCorrection
import Erdos1052Z11SixLargeBinaryBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoLargeNonseedElevenBound

open scoped BigOperators
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenTerminalCorrection (terminal_eleven_correction_bound)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenWeightBounds
  (core45_small_eleven_successor_weight_le_350 core45_single_large_eleven_seed_successor_bounds)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers
  (core45_two_large_nonseeds_have_binary_and_eleven_suppliers)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5000

private theorem successor_two_eleven_power_le (r : ℕ) :
    (2 : ℕ) ^ padicValNat 2 (r + 1) * 11 ^ padicValNat 11 (r + 1) ≤ r + 1 :=
  Nat.le_of_dvd (Nat.succ_pos r) (((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd
    pow_padicValNat_dvd pow_padicValNat_dvd)

/-- The successor of a binary seed divisor simultaneously bounds its own
eleven power and a nonseed prime that it supplies. -/
theorem binary_supplier_joint_weight_pow_le {B : Finset ℕ} {m p r : ℕ}
    (hPrime : ∀ q ∈ B, q.Prime) (hProd : (∏ q ∈ B, q) ≤ 2 ^ m)
    (hp : p ∈ B) (hr : r.Prime) (hr11 : r ≠ 11) (hrDvd : r ∣ p + 1) :
    (2 : ℕ) ^ padicValNat 2 (r + 1) *
      11 ^ (padicValNat 11 (r + 1) + ∑ q ∈ B, padicValNat 11 (q + 1)) ≤
      2 ^ (m + B.card + 1) := by
  let W (q : ℕ) := padicValNat 11 (q + 1)
  have hCoprime : r.Coprime 11 := (Nat.coprime_primes hr (by decide : Nat.Prime 11)).mpr hr11
  have hpDvd : r * 11 ^ W p ∣ p + 1 :=
    (hCoprime.pow_right _).mul_dvd_of_dvd_of_dvd hrDvd pow_padicValNat_dvd
  have hOthers : (∏ q ∈ B.erase p, 11 ^ W q) ∣ ∏ q ∈ B.erase p, (q + 1) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hAll : r * 11 ^ (∑ q ∈ B, W q) ∣ ∏ q ∈ B, (q + 1) := calc
    _ = (r * 11 ^ W p) * (∏ q ∈ B.erase p, 11 ^ W q) := by
      rw [← Finset.sum_erase_add B W hp, pow_add, Finset.prod_pow_eq_pow_sum]
      ac_rfl
    _ ∣ (p + 1) * (∏ q ∈ B.erase p, (q + 1)) := mul_dvd_mul hpDvd hOthers
    _ = _ := Finset.mul_prod_erase B (fun q => q + 1) hp
  have hBSize : (∏ q ∈ B, (q + 1)) ≤ (2 : ℕ) ^ (m + B.card) := calc
    _ ≤ ∏ q ∈ B, 2 * q := Finset.prod_le_prod' fun q hq => by
      have hPos := (hPrime q hq).pos
      omega
    _ = (2 : ℕ) ^ B.card * ∏ q ∈ B, q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ B.card * 2 ^ m := Nat.mul_le_mul_left _ hProd
    _ = _ := by rw [← pow_add, Nat.add_comm B.card m]
  have hrBound : (2 : ℕ) ^ padicValNat 2 (r + 1) * 11 ^ W r ≤ 2 * r :=
    (successor_two_eleven_power_le r).trans (by have := hr.pos; omega)
  calc
    _ = ((2 : ℕ) ^ padicValNat 2 (r + 1) * 11 ^ W r) * 11 ^ (∑ q ∈ B, W q) := by
      change (2 : ℕ) ^ padicValNat 2 (r + 1) * 11 ^ (W r + ∑ q ∈ B, W q) = _
      rw [pow_add, mul_assoc]
    _ ≤ (2 * r) * 11 ^ (∑ q ∈ B, W q) := Nat.mul_le_mul_right _ hrBound
    _ = 2 * (r * 11 ^ (∑ q ∈ B, W q)) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (∏ q ∈ B, (q + 1)) := Nat.mul_le_mul_left _
      (Nat.le_of_dvd (Finset.prod_pos fun q _ => Nat.succ_pos q) hAll)
    _ ≤ 2 * 2 ^ (m + B.card) := Nat.mul_le_mul_left _ hBSize
    _ = _ := by rw [pow_succ, Nat.mul_comm]

private theorem eleven_exponent_le_8214_of_binary_cap {m A : ℕ} (hm : m < 28406)
    (hPow : (11 : ℕ) ^ A ≤ 2 ^ (m + 4)) : A ≤ 8214 := by
  have hCompare : (2 : ℕ) ^ (83 * A) ≤ 2 ^ ((m + 4) * 24) := calc
    _ = ((2 : ℕ) ^ 83) ^ A := pow_mul _ _ _
    _ ≤ ((11 : ℕ) ^ 24) ^ A := Nat.pow_le_pow_left (by decide +kernel) A
    _ = ((11 : ℕ) ^ A) ^ 24 := by simp only [← pow_mul, Nat.mul_comm 24 A]
    _ ≤ ((2 : ℕ) ^ (m + 4)) ^ 24 := Nat.pow_le_pow_left hPow 24
    _ = _ := (pow_mul _ _ _).symm
  have hExponents := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hCompare
  omega

private theorem terminal_eleven_weight_le_1187_of_seed_magnitude {s y Y e j : ℕ}
    (hs : 0 < s) (hj : j ≤ e) (hDvd : 11 ^ j ∣ s + 1)
    (hSeed : 122 * Y = 1 + (11 : ℕ) ^ e) (hyY : y ∣ Y)
    (hsy : s < y) (hSupplier : s ∣ y + 1)
    (hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 778 * 2 ^ 1412) * (s + 1)) :
    j ≤ 1187 := by
  let C : ℕ := 11 ^ 778 * 2 ^ 1412
  have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hBound : s * (11 ^ j - 1) ≤ s * (8 * C) := calc
    _ ≤ 244 * Y := terminal_eleven_correction_bound hDvd hj hSeed hyY hsy hSupplier
    _ = 2 * (122 * Y) := by ring
    _ = 2 * (1 + (11 : ℕ) ^ e) := by rw [hSeed]
    _ ≤ 4 * 11 ^ e := by omega
    _ ≤ 4 * (C * (s + 1)) := Nat.mul_le_mul_left _ hMagnitude
    _ ≤ 4 * (C * (2 * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have hCap := Nat.le_of_mul_le_mul_left hBound hs
  by_contra! hBig
  have hLower : (11 : ℕ) ^ 1188 - 1 ≤ 11 ^ j - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hBig) _
  exact (by decide +kernel : 8 * ((11 : ℕ) ^ 778 * 2 ^ 1412) < 11 ^ 1188 - 1).not_ge
    (hLower.trans hCap)

/-- With two large exteriors outside both seeds and only one large eleven
seed divisor, the eleven exponent has a uniform upper bound. -/
theorem core45_eleven_le_10179_of_two_large_nonseeds_one_large_eleven {n b : ℕ}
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
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 → E.card = 1 → e ≤ 10179 := by
  intro P T G m e E N hCount hG hN hE
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Q := T.filter (fun p => p ∣ X)
  let B := G.filter (fun p => p ∣ X)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  obtain ⟨r, s, p, y, hrs, hNSet, hpB, hyE, _, _, hsBefore, hrDvd, hsDvd, _, _, hmBudget⟩ :=
    core45_two_large_nonseeds_have_binary_and_eleven_suppliers h hS hm4 he4 hb hCore hCount hG hN
  change N = {r, s} at hNSet
  change p ∈ B at hpB
  change y ∈ E at hyE
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  have hESet : E = {y} := by
    obtain ⟨z, hSet⟩ := Finset.card_eq_one.mp hE
    have hyz := Finset.mem_singleton.mp (hSet ▸ hyE)
    subst z
    exact hSet
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨ (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCard : B.card = 3 := by omega
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (q : ℕ) (hq : q ∈ T) : q.Prime := (hP q (Finset.mem_sdiff.mp hq).1).1
  have hPrimeG (q : ℕ) (hq : q ∈ G) : q.Prime := hPrimeT q (Finset.mem_of_mem_filter _ hq)
  have hGSize (q : ℕ) (hq : q ∈ G) : 122 < q :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2
  have hrN : r ∈ N := by rw [hNSet]; exact Finset.mem_insert_self _ _
  have hsN : s ∈ N := by
    rw [hNSet]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrP : r ∈ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _
    (show r ∈ G from Finset.mem_of_mem_filter _ hrN))).1
  have hsPos : 0 < s := (hPrimeG s (Finset.mem_of_mem_filter _ hsN)).pos
  have hr11 : r ≠ 11 := fun hEq => (Finset.mem_filter.mp hrP).2 (Finset.mem_singleton.mpr hEq)
  have hPrimeB (q : ℕ) (hq : q ∈ B) : q.Prime := hPrimeG q (Finset.mem_of_mem_filter _ hq)
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hGSum : (∑ q ∈ G, W q) = ((∑ q ∈ B, W q) + W y) + (W r + W s) := by
    rw [hPartition, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.sum_union hBE, hESet, hNSet, Finset.sum_singleton, Finset.sum_pair hrs]
  have hTSum : (∑ q ∈ T, W q) = (∑ q ∈ S, W q) + ∑ q ∈ G, W q := by
    symm
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ (10 : ℕ) ^ 45) W
  have heEq : e = ∑ q ∈ P, W q := core45_eleven_weight_eq hP hBalance hm4 he4
  rw [← Finset.sum_sdiff (f := W) hCP] at heEq
  change e = (∑ q ∈ T, W q) + ∑ q ∈ C, W q at heEq
  rw [hTSum, hGSum] at heEq
  have hCoreW : (∑ q ∈ C, W q) ≤ 80 := core45_eleven_successor_weight_le hb
  have hSmallW : (∑ q ∈ S, W q) ≤ 350 :=
    core45_small_eleven_successor_weight_le_350 h hS hm4 he4 hb hCore hCount
  obtain ⟨_, _, _, _, _, hyWeight⟩ :=
    core45_single_large_eleven_seed_successor_bounds h hS hm4 he4 hb hCore hCount hE hyG hyY
  change W y ≤ 348 at hyWeight
  let A := W r + ∑ q ∈ B, W q
  let j := W s
  have heBudget : e ≤ 778 + A + j := by dsimp only [A, j]; omega
  have hj : j ≤ e := by dsimp only [j]; omega
  have hBQ : B ⊆ Q := fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hq), (Finset.mem_filter.mp hq).2⟩
  have hQProd : (∏ q ∈ Q, q) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hXCap : X ≤ 2 ^ m := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ m := Nat.pow_pos (by decide)
    omega
  have hBProd : (∏ q ∈ B, q) ≤ 2 ^ m := calc
    _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun q hq _ =>
      (hPrimeT q (Finset.mem_of_mem_filter _ hq)).pos
    _ = X := hQProd
    _ ≤ _ := hXCap
  let wR := padicValNat 2 (r + 1)
  let wS := padicValNat 2 (s + 1)
  have hJoint : (2 : ℕ) ^ wR * 11 ^ A ≤ 2 ^ (m + 4) := by
    simpa only [wR, A, W, hBCard, Nat.add_assoc] using
      binary_supplier_joint_weight_pow_le hPrimeB hBProd hpB (hP r hrP).1 hr11 hrDvd
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hwRPos : 0 < (2 : ℕ) ^ wR := Nat.pow_pos (by decide)
  have hACap : A ≤ 8214 := eleven_exponent_le_8214_of_binary_cap hmHi
    ((Nat.le_mul_of_pos_left _ hwRPos).trans hJoint)
  have hBudget : m ≤ 1408 + wR + wS := hmBudget
  have hAUpper : (11 : ℕ) ^ A ≤ 2 ^ (1412 + wS) := by
    apply Nat.le_of_mul_le_mul_left _ hwRPos
    calc
      _ ≤ 2 ^ (m + 4) := hJoint
      _ ≤ 2 ^ (wR + (1412 + wS)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_add _ _ _
  have hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 778 * 2 ^ 1412) * (s + 1) := calc
    _ ≤ 11 ^ (778 + A + j) := Nat.pow_le_pow_right (by decide) heBudget
    _ = 11 ^ 778 * 11 ^ A * 11 ^ j := by rw [pow_add, pow_add]
    _ ≤ 11 ^ 778 * 2 ^ (1412 + wS) * 11 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAUpper)
    _ = (11 ^ 778 * 2 ^ 1412) * (2 ^ wS * 11 ^ j) := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (successor_two_eleven_power_le s)
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    apply Nat.mul_div_cancel'
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hjCap := terminal_eleven_weight_le_1187_of_seed_magnitude hsPos hj
    (pow_padicValNat_dvd : (11 : ℕ) ^ j ∣ s + 1) hSeed hyY (by omega) hsDvd hMagnitude
  omega

#print axioms binary_supplier_joint_weight_pow_le
#print axioms core45_eleven_le_10179_of_two_large_nonseeds_one_large_eleven

end OMA.Erdos1052Z11TwoLargeNonseedElevenBound
