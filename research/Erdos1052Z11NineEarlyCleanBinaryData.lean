import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineSophieEarlyCleanResidues
import Erdos1052Z11NineSophieSecondWeightFactor
import Erdos1052Z11NineFiveBinarySupplierAboveFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineEarlyCleanBinaryData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieSecondWeightFactor (second_eleven_prime_factor_of_sophie_gap)
open OMA.Erdos1052Z11NineSophieEarlyCleanResidues
  (sophie_early_clean_avoids_raw_residue sophie_early_clean_raw_second_weight_gap)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private small_eleven_factor_cut from Erdos1052Z11NineFiveBinarySupplierAboveFloor

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

/-- Clean early binary successors share one ordinary cofactor budget,
and each Sophie block has two distinct factors of bounded eleven weight. -/
theorem core45_nine_early_clean_binary_data {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let u := m / 2
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → 2657 ≤ u → u ≤ 4156 →
      (∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1) →
      ∃ cf j : ℕ → ℕ, (∀ p ∈ B, 0 < cf p) ∧ (∏ p ∈ B, cf p) ≤ 10 ^ 508 ∧
        (∀ p ∈ B, p + 1 = 2 * 11 ^ j p * cf p) ∧
        ∀ sign : Bool, ∃ p q : ℕ, p ∈ (Q sign).primeFactors ∧ q ∈ (Q sign).primeFactors ∧
          p ≠ q ∧ j p ≤ 3 ∧ j q ≤ 498 := by
  intro P T G m B u Q hCount hNine huLo huHi hClean
  change m % 4 = 2 at hm4
  have hmEven : m % 2 = 0 := by omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ B) : p.Prime ∧ p ≠ 2 := by
    have hpP : p ∈ P := hGP (hBG hp)
    obtain ⟨hpTwo, hpN⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_filter _ hpP)
    exact ⟨Nat.prime_of_mem_primeFactors hpN, hpTwo⟩
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime := (hPrime p hp).1
  obtain ⟨j,D,hEach,hJoint⟩ :=
    core45_nine_joint_successor_support (I := B) h hS hm4 he4 hb hCore hCount hNine hBG
  let cf (p : ℕ) := ∏ q ∈ D p, q
  have hShape (p : ℕ) (hp : p ∈ B) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hNoChild : G.filter (fun q => q ∣ p + 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hq
      exact hClean p hp q hqG hqDvd
    have hpDvd : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    have hWeight := binary_weight_of_even_seed (hPrimes p hp) (hPrime p hp).2 hmEven hpDvd
    have hFromSupport := (hEach p hp).2.2
    change p + 1 = 2 ^ padicValNat 2 (p + 1) * 11 ^ j p * cf p *
      (∏ q ∈ G.filter (fun q => q ∣ p + 1), q) at hFromSupport
    simpa only [hNoChild, Finset.prod_empty, hWeight, pow_one, mul_one] using hFromSupport
  have hPositive (p : ℕ) (hp : p ∈ B) : 0 < cf p := by
    apply Nat.pos_of_ne_zero
    intro hZero
    have hEq := hShape p hp
    simp [hZero] at hEq
  have hCfCap (p : ℕ) (hp : p ∈ B) : cf p ≤ 10 ^ 508 :=
    (Finset.single_le_prod' (f := cf) (fun q hq => Nat.succ_le_of_lt (hPositive q hq)) hp).trans hJoint
  have hJLe (p : ℕ) (hp : p ∈ B) : j p ≤ padicValNat 11 (p + 1) := by
    apply (Nat.pow_dvd_iff_le_padicValNat (by decide : (11 : ℕ) ≠ 1) (Nat.succ_ne_zero p)).mp
    change (11 : ℕ) ^ j p ∣ p + 1
    rw [hShape p hp]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  refine ⟨cf, j, hPositive, hJoint, hShape, ?_⟩
  intro sign
  have hResidue := sophie_early_clean_avoids_raw_residue huLo huHi huOdd sign
  obtain ⟨p, hp, hpDiv, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hResidue
  have hpJ := (hJLe p hp).trans hpVal
  have hpCut : p < 10 ^ 512 := calc
    _ ≤ p + 1 := Nat.le_succ _
    _ = 2 * 11 ^ j p * cf p := hShape p hp
    _ ≤ 2 * 11 ^ 3 * 10 ^ 508 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hpJ)) (hCfCap p hp)
    _ < _ := small_eleven_factor_cut
  have hGap := sophie_early_clean_raw_second_weight_gap huLo huHi huOdd sign
  obtain ⟨q, hq, hqDiv, hqp, hqVal⟩ :=
    second_eleven_prime_factor_of_sophie_gap huOdd huEnough hProduct hPrimes
      sign hp hpDiv hpCut hGap
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hNZ : Q sign ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  exact ⟨p, q, Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpDiv, hNZ⟩,
    Nat.mem_primeFactors.mpr ⟨hPrimes q hq, hqDiv, hNZ⟩, hqp.symm, hpJ, (hJLe q hq).trans hqVal⟩

#print axioms core45_nine_early_clean_binary_data

end OMA.Erdos1052Z11NineEarlyCleanBinaryData
