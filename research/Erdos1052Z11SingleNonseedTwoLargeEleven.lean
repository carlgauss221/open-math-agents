import Erdos1052Z11SingleNonseedJointObstruction
import Erdos1052Z11SingleNonseedOneElevenBelow5154
import Erdos1052Z11BinarySeedSuccessorWeightSum
import Erdos1052Z11ElevenChainResidueThrough10400
import Erdos1052Z11ElevenTerminalMagnitude
import Erdos1052Z11SixLargeBinaryBound

namespace OMA.Erdos1052Z11SingleNonseedTwoLargeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_single_large_nonseed_with_eleven_supplier)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenWeightBounds
  (core45_small_eleven_successor_weight_le_350 core45_single_large_eleven_seed_successor_bounds)
open OMA.Erdos1052Z11SingleNonseedJointObstruction (single_nonseed_successor_budget)
open OMA.Erdos1052Z11BinarySeedSuccessorWeightSum
  (binary_seed_successor_weight_pow_le binary_seed_successor_weight_sum_le_refined)
open OMA.Erdos1052Z11ElevenChainResidueThrough10400 (eleven_residue_at_exponent_5154_to_10400)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11ElevenTerminalCorrection (no_terminal_of_eleven_correction)
open OMA.Erdos1052Z11ElevenTerminalMagnitude
  (joint_terminal_threshold_of_subexponents joint_exponent_bounds_in_middle_window
   terminal_eleven_weight_le_1187)
open OMA.Erdos1052Z11SingleNonseedOneElevenBelow5154
  (core45_one_large_nonseed_one_large_eleven_ge_5154)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

/-- Above the first finite window, a unique large eleven seed divisor is
incompatible with the binary and eleven weights of the only large nonseed. -/
theorem core45_no_single_large_eleven_from_5154 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 5154 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun p => p ∣ Y)).card ≠ 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun p => p ∣ Y)).card ≠ 1
  intro hCount hG hN hYG
  have hmLo : 5314 ≤ m := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨r, hrEq, hmWeight, y, hyG, hry, hrDvd, hyY, _⟩ :=
    core45_single_large_nonseed_with_eleven_supplier h hS hm4 he4 hb hCore
      (by omega) hCount hG hN
  change m ≤ 1408 + padicValNat 2 (r + 1) at hmWeight
  change y ∣ Y at hyY
  have hSmall := core45_small_eleven_successor_weight_le_350 h hS hm4 he4 hb hCore hCount
  obtain ⟨_, _, _, _, _, hyWeight⟩ :=
    core45_single_large_eleven_seed_successor_bounds h hS hm4 he4 hb hCore hCount hYG hyG hyY
  obtain ⟨hrPos, hjLe, B, hBCard, hBinary, heWeight⟩ :=
    single_nonseed_successor_budget h hS hm4 he4 hb hCore hry hG hrEq hyG hyY hYG hSmall hyWeight
  let w := ∑ p ∈ B, padicValNat 11 (p + 1)
  let j := padicValNat 11 (r + 1)
  let a := m - 1408
  change j ≤ e at hjLe
  change e ≤ 778 + w + j at heWeight
  change 5154 ≤ e at heLo
  have hRefined : w ≤ 24 * (m + 5) / 83 :=
    binary_seed_successor_weight_sum_le_refined
      (fun p hp => (hBinary p hp).1) (fun p hp => (hBinary p hp).2) hBCard
  have hTwo : (2 : ℕ) ^ a ∣ r + 1 :=
    (pow_dvd_pow 2 (by dsimp only [a]; omega : a ≤ padicValNat 2 (r + 1))).trans pow_padicValNat_dvd
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    apply Nat.mul_div_cancel'
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  by_cases heHi : e < 10400
  · let A := 7 * e / 4 - 15
    obtain ⟨hM, hYPos, hYBound, hYRem⟩ :=
      eleven_residue_at_exponent_5154_to_10400 heLo heHi he4
    have hrWeight : padicValNat 2 (r + 1) ≤ A - 1 := by
      by_contra! hrHigh
      have hPow : (2 : ℕ) ^ A ∣ r + 1 :=
        (pow_dvd_pow 2 (by omega : A ≤ padicValNat 2 (r + 1))).trans pow_padicValNat_dvd
      exact no_terminal_of_chain_of_residue hM hPow hYPos hYBound hYRem hyY (Or.inl ⟨hry, hrDvd⟩)
    have hmCut : m ≤ 1392 + 7 * e / 4 := by dsimp only [A] at hrWeight; omega
    let j' := e - (778 + w)
    obtain ⟨hjPos, hjExp⟩ := joint_exponent_bounds_in_middle_window heLo hmLo hmCut hRefined
    have hj' : j' ≤ j := by dsimp only [j']; omega
    have hEleven : (11 : ℕ) ^ j' ∣ r + 1 := (pow_dvd_pow 11 hj').trans pow_padicValNat_dvd
    have hCoprime : (2 : ℕ).Coprime 11 := by decide
    have hJoint := (hCoprime.pow a j').mul_dvd_of_dvd_of_dvd hTwo hEleven
    exact no_terminal_of_eleven_correction hJoint (dvd_mul_left _ _) (hj'.trans hjLe)
      hSeed hyY hry hrDvd (joint_terminal_threshold_of_subexponents hjPos hjExp)
  · have hPow : (11 : ℕ) ^ w ≤ 2 ^ (m + 5) :=
      (binary_seed_successor_weight_pow_le
        (fun p hp => (hBinary p hp).1) (fun p hp => (hBinary p hp).2)).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hj := terminal_eleven_weight_le_1187 (by omega) hrPos heWeight hjLe hPow hTwo
      (pow_padicValNat_dvd : (11 : ℕ) ^ j ∣ r + 1) hSeed hyY hry hrDvd
    omega

/-- In either core, one large exterior outside the seeds requires at least
two large divisors of the normalized eleven seed. -/
theorem core45_one_large_nonseed_has_two_large_eleven {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → 2 ≤ (G.filter (fun p => p ∣ Y)).card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → 2 ≤ (G.filter (fun p => p ∣ Y)).card
  intro hCount hG hN
  obtain ⟨y, hy, hyY, _, _, _⟩ := core45_six_large_nonseed_weight_budget_1408
    h hS hm4 he4 hb hCore hCount hG
  have hPos : 0 < (G.filter (fun p => p ∣ Y)).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyY⟩⟩
  by_contra! hShort
  have hOne : (G.filter (fun p => p ∣ Y)).card = 1 := by omega
  have heLo := core45_one_large_nonseed_one_large_eleven_ge_5154 h hS hm4 he4 hb hCore hCount hG hN hOne
  exact core45_no_single_large_eleven_from_5154 h hS hm4 he4 hb hCore heLo hCount hG hN hOne

#print axioms core45_no_single_large_eleven_from_5154
#print axioms core45_one_large_nonseed_has_two_large_eleven

end OMA.Erdos1052Z11SingleNonseedTwoLargeEleven
