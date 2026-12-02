import Erdos1052Z11NineTwoElevenCleanTripleBudget
import Erdos1052Z11NineSophieEarlyCleanResidues
import Erdos1052Z11ElevenSeedPositiveCorrection
import Mathlib.Tactic.Ring
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenEarlyCleanPairCost

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieEarlyCleanResidues (sophie_early_clean_avoids_raw_residue)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

private def pairModulusExponent (u : ℕ) : ℕ :=
  if u ≤ 2699 then 385 else if u = 2897 then 419 else 420

private def normalizedPairCheck (u : ℕ) (sign : Bool) : Bool :=
  let Q := if sign then plusBlock u else minusBlock u
  let K := pairModulusExponent u
  let D := (10 : ℕ) ^ 508 / 2 ^ (if u ≤ 2699 then 375 else 253)
  decide (Q % 11 ^ K + 2 * 11 ^ 3 * D < 11 ^ K ∧ 4 * 11 ^ (K + 2) * D < Q)

private theorem normalized_pair_rows_checked :
    (nineTwoElevenShortIndices.filter (fun u => decide (2657 ≤ u ∧ u ≤ 4156))).all
      (fun u => normalizedPairCheck u false && normalizedPairCheck u true) = true := by
  decide +kernel

private theorem normalized_pair_check_of_mem {u : ℕ}
    (huLo : 2657 ≤ u) (huHi : u ≤ 4156) (huMember : u ∈ nineTwoElevenShortIndices) (sign : Bool) :
    normalizedPairCheck u sign = true := by
  have hMember : u ∈ nineTwoElevenShortIndices.filter (fun v => decide (2657 ≤ v ∧ v ≤ 4156)) :=
    List.mem_filter.mpr ⟨huMember, decide_eq_true ⟨huLo, huHi⟩⟩
  have hBoth := Bool.and_eq_true_iff.mp (List.all_eq_true.mp normalized_pair_rows_checked u hMember)
  cases sign
  · exact hBoth.1
  · exact hBoth.2

private theorem clean_pair_outside_cofactor_le {Q p q A B Z j k s K : ℕ}
    (hProduct : Q = p * q) (hpPos : 0 < p) (hBPos : 0 < B)
    (hpSucc : p + 1 = 2 * 11 ^ j * A) (hqSucc : q + 1 = 2 * 11 ^ k * B) (hj : j ≤ 3)
    (hBudget : A * B * Z ≤ 10 ^ 508)
    (hUpper : Q % 11 ^ K + 2 * 11 ^ 3 * (10 ^ 508 / 2 ^ s) < 11 ^ K)
    (hSize : 4 * 11 ^ (K + 2) * (10 ^ 508 / 2 ^ s) < Q) :
    Z ≤ 2 ^ s := by
  by_contra hNot
  let D : ℕ := 10 ^ 508 / 2 ^ s
  have hZ : (2 : ℕ) ^ s ≤ Z := by omega
  have hAB : A * B ≤ D := (Nat.le_div_iff_mul_le (Nat.pow_pos Nat.zero_lt_two)).mpr
    ((Nat.mul_le_mul_left (A * B) hZ).trans hBudget)
  have hA : A ≤ D := (Nat.le_mul_of_pos_right A hBPos).trans hAB
  have hpLe : p ≤ 2 * 11 ^ 3 * A := calc
    p ≤ p + 1 := Nat.le_succ _
    _ = 2 * 11 ^ j * A := hpSucc
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))
  have hpSmall : p ≤ 2 * 11 ^ 3 * D := hpLe.trans (Nat.mul_le_mul_left _ hA)
  have hk : k < K := by
    by_contra hkNot
    have hDiv : (11 : ℕ) ^ K ∣ Q + p := by
      rw [hProduct, ← Nat.mul_succ]
      change (11 : ℕ) ^ K ∣ p * (q + 1)
      rw [hqSucc]
      exact (((pow_dvd_pow 11 (show K ≤ k by omega)).mul_left 2).mul_right B).mul_left p
    exact positive_correction_not_dvd hpPos hpSmall hUpper hDiv
  have hqLe : q ≤ 2 * 11 ^ k * B := (Nat.le_succ q).trans_eq hqSucc
  have hPow : (11 : ℕ) ^ (3 + k) ≤ 11 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hBlock : Q ≤ 4 * 11 ^ (K + 2) * D := calc
    Q = p * q := hProduct
    _ ≤ (2 * 11 ^ 3 * A) * (2 * 11 ^ k * B) := Nat.mul_le_mul hpLe hqLe
    _ = 4 * 11 ^ (3 + k) * (A * B) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hPow) hAB
  exact hSize.not_ge hBlock

/-- A clean two-factor Sophie block restricts the joint ordinary cofactors
of all nine large exterior primes outside that block. -/
theorem core45_nine_three_eleven_early_clean_pair_budget {n b : ℕ} {cf : ℕ → ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let Q := if sign then plusBlock u else minusBlock u
    let F := Q.primeFactors
    T.card ≤ 20 → G.card = 9 → 2657 ≤ u → u ≤ 4156 → u ∈ nineTwoElevenShortIndices →
      (∀ p ∈ G, 0 < cf p) → (∏ p ∈ G, cf p) ≤ 10 ^ 508 →
      (∀ p ∈ F, p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * cf p) →
      F.card = 2 → (∏ p ∈ G \ F, cf p) ≤ (2 : ℕ) ^ (if u ≤ 2699 then 375 else 253) := by
  intro P T G m u Q F hCount hNine huLo huHi huMember hPositive hBudget hClean hCard
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hBProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP (hBG hp))))
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hQDiv : Q ∣ ∏ p ∈ B, p := by
    rw [hBProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hQNZ : Q ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  obtain ⟨hFB, hFProduct⟩ := divisor_prime_factors_of_prime_product hPrimes hQDiv
  change F ⊆ B at hFB
  change (∏ p ∈ F, p) = Q at hFProduct
  have hFG : F ⊆ G := hFB.trans hBG
  have hResidue := sophie_early_clean_avoids_raw_residue huLo huHi huOdd sign
  obtain ⟨p, hpB, hpDiv, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hBProduct hPrimes sign hResidue
  have hpF : p ∈ F := Nat.mem_primeFactors.mpr ⟨hPrimes p hpB, hpDiv, hQNZ⟩
  have hEraseCard : (F.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpF, hCard]
  obtain ⟨q, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hqE : q ∈ F.erase p := hErase.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hqE
  have hF : F = {p, q} := by rw [← Finset.insert_erase hpF, hErase]
  have hProduct : Q = p * q := by rw [← hFProduct, hF, Finset.prod_pair hqp.symm]
  have hCfProduct : (∏ v ∈ F, cf v) = cf p * cf q := by rw [hF, Finset.prod_pair hqp.symm]
  have hJoint : cf p * cf q * (∏ v ∈ G \ F, cf v) ≤ 10 ^ 508 := calc
    _ = (∏ v ∈ G \ F, cf v) * (∏ v ∈ F, cf v) := by rw [hCfProduct, Nat.mul_comm]
    _ = ∏ v ∈ G, cf v := Finset.prod_sdiff hFG
    _ ≤ _ := hBudget
  have hChecked := normalized_pair_check_of_mem huLo huHi huMember sign
  unfold normalizedPairCheck at hChecked
  obtain ⟨hUpper, hSize⟩ := of_decide_eq_true hChecked
  exact clean_pair_outside_cofactor_le hProduct (hPrimes p hpB).pos (hPositive q (hFG hqF))
    (hClean p hpF) (hClean q hqF) hpVal hJoint hUpper hSize

#print axioms core45_nine_three_eleven_early_clean_pair_budget

end OMA.Erdos1052Z11NineThreeElevenEarlyCleanPairCost
