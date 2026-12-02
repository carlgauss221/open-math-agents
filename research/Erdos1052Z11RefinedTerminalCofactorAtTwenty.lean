import Erdos1052Z11TwoBinaryCasesBelow3566
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11SmallSeedPackingAtLaterEleven
import Erdos1052Z11ElevenSeedCofactorBudgetTwoBinaryCases
import Erdos1052Z11TerminalCofactorRelationsEarly
import Erdos1052Z11HighElevenSeedSuccessor2974
import Erdos1052Z11RefinedCofactorBounds
import Erdos1052Z11RefinedCofactorLatticeKernel

namespace OMA.Erdos1052Z11RefinedTerminalCofactorAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryCasesBelow3566 (core45_two_binary_cases_of_eleven_between_3202_3566)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11SmallSeedPackingAtLaterEleven (core45_small_seed_packing_at_later_eleven)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetTwoBinaryCases (core45_eleven_seed_cofactor_budget_two_binary_cases)
open OMA.Erdos1052Z11EarlyBinaryBlockWeights (earlyBinaryWeightCap)
open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11TerminalCofactorRelationsEarly (terminal_cofactor_relations_early)
open OMA.Erdos1052Z11HighElevenSeedSuccessor2974 (terminal_eleven_weight_eq_at_2974)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)
open OMA.Erdos1052Z11RefinedCofactorBounds (large_eleven_seed_successor_high_of_equation terminal_cofactor_product_le)
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks (checkRefinedCofactorLatticeRow)
open OMA.Erdos1052Z11RefinedCofactorLatticeKernel (refined_cofactor_lattice_row_excludes)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

set_option exponentiation.threshold 10000

/-- Checked rows cover the feasible terminal weights by the monotone binary budget. -/
def RefinedTerminalRowsCover (e : ℕ) : Prop :=
  ∀ {k j w : ℕ}, 1 ≤ k → k ≤ 5 → j < k → terminalWeightFloor2974 k ≤ w → w ≤ 4934 →
    ∃ kMax : ℕ, k ≤ kMax ∧ kMax ≤ 5 ∧ ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow e kMax j row = true

private theorem terminal_seed_remainder_pos {e w : ℕ} (he : e = 3202 ∨ e = 3214)
    (hw : 1 ≤ w) : 0 < earlyTerminalSeedRemainder e w := by
  apply Nat.pos_of_ne_zero
  intro hZero
  have hDvd : 2 ^ w ∣ earlyElevenSeed e := Nat.dvd_of_mod_eq_zero hZero
  have hOdd : ¬ (2 : ℕ) ∣ earlyElevenSeed e := by
    rcases he with he | he <;> rw [he] <;> decide +kernel
  exact hOdd ((pow_dvd_pow 2 hw).trans hDvd)

private theorem binary_caps_eq (l : ℕ) :
    earlyBinaryWeightCap l = binaryElevenCapForCount2974 l := by
  rfl

private theorem binary_cap_mono {i l : ℕ} (hi : 1 ≤ i) (hil : i ≤ l) (hl : l ≤ 5) :
    binaryElevenCapForCount2974 i ≤ binaryElevenCapForCount2974 l := by
  have hiUpper : i ≤ 5 := hil.trans hl
  have hlLower : 1 ≤ l := hi.trans hil
  interval_cases i <;> interval_cases l <;>
    norm_num [binaryElevenCapForCount2974] at hil ⊢

/-- The checked refined rows exclude both exponents in the twenty-exterior profile. -/
theorem core45_refined_terminal_cofactor_contradiction {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 3202 ∨ n.factorization 11 = 3214)
    (hCoverage : RefinedTerminalRowsCover (n.factorization 11)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → False := by
  intro P T G m e N hCount hG hOne
  have heLo : 3202 ≤ n.factorization 11 := by omega
  have heHi : n.factorization 11 < 3566 := by omega
  have hmCases := (core45_two_binary_cases_of_eleven_between_3202_3566
    h hS hm4 he4 hb hCore heLo heHi hCount hG hOne).1
  change e = 3202 ∨ e = 3214 at he
  change RefinedTerminalRowsCover e at hCoverage
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  obtain ⟨_, hkHi, hLLo, hjLt, hLJK, _, _, hW2, hW3, hW4, hW5,
    r, hrN, hwLo, hwHi, hmEq, _, _, _, _, _⟩ :=
    core45_small_seed_packing_at_later_eleven h hS hm4 he4 hb hCore he hmCases hCount hG hOne
  let k := K.card
  let j := J.card
  let w := padicValNat 2 (r + 1)
  change k ≤ 5 at hkHi
  change j + 1 ≤ k at hjLt
  change L.card + j = k at hLJK
  change 1 ≤ L.card at hLLo
  have hLHi : L.card ≤ 5 := by omega
  change (2 ≤ k → W ≤ 734) at hW2
  change (3 ≤ k → W ≤ 609) at hW3
  change (4 ≤ k → W ≤ 480) at hW4
  change (5 ≤ k → W ≤ 332) at hW5
  change N = {r} at hrN
  change 4067 ≤ w at hwLo
  change w ≤ 4934 at hwHi
  change m = W + 384 + w at hmEq
  change m = 5314 ∨ m = 5318 at hmCases
  have hkLo : 1 ≤ k := by omega
  have hj : j < k := by omega
  have hjHi : j ≤ 4 := by omega
  have hmLo : 5314 ≤ m := by omega
  have hWLo : 4930 - w ≤ W := by omega
  have hwFloor : terminalWeightFloor2974 k ≤ w := by
    interval_cases k <;> simp only [terminalWeightFloor2974] <;> omega
  have hrMem : r ∈ N := hrN.symm ▸ Finset.mem_singleton_self r
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrMem).1).1
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hrT).1
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hrP))
  have hrEleven : r ≠ 11 := by simpa using (Finset.mem_filter.mp hrP).2
  have hrNo11 : ¬ 11 ∣ r := by
    intro hDvd
    rcases (Nat.dvd_prime hrPrime).mp hDvd with hEq | hEq
    · omega
    · exact hrEleven hEq.symm
  obtain ⟨r', hr'N, y, hy, hOrder, hLink, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  change r' ∈ N at hr'N
  have hrEq : r' = r := by simpa only [hrN, Finset.mem_singleton] using hr'N
  subst r'
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  obtain ⟨d, hProduct⟩ := hyY
  have hStrictOrder := Nat.lt_of_succ_le hOrder
  obtain ⟨hJoint, z, _, hdEq, hBudget⟩ :=
    core45_eleven_seed_cofactor_budget_two_binary_cases h hS hm4 he4 hb hCore hmCases
      hCount hG hOne hLLo hLHi hrN hyG hProduct
  change 2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 at hJoint
  have hJointLo : 2 ^ (4930 - w) * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 :=
    (Nat.mul_le_mul_right (11 ^ W11) (Nat.pow_le_pow_right (by decide) hWLo)).trans hJoint
  let s := ∏ p ∈ J, p
  change d = z * s at hdEq
  have hsPos : 0 < s := Finset.prod_pos fun p hp => by
    have hpT : p ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp)
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    exact (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))).pos
  have hsCap : s ≤ smallElevenSeedProductCap2974 j := calc
    s ≤ ∏ _p ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _p hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp : _ ∈ S)).2
    _ = smallElevenSeedProductCap2974 j := by
      simp only [Finset.prod_const, ← pow_mul, smallElevenSeedProductCap2974, j]
  have hsOne (hj0 : j = 0) : s = 1 := by
    have hEmpty : J = ∅ := Finset.card_eq_zero.mp hj0
    simp only [s, hEmpty, Finset.prod_empty]
  change earlyElevenSeed e = y * d at hProduct
  have hYProduct : earlyElevenSeed e = y * z * s := by
    simpa only [hdEq, Nat.mul_assoc] using hProduct
  have hL : L.card = k - j := by omega
  change e ≤ earlyBinaryWeightCap L.card + W11 + padicValNat 11 (r + 1) +
    padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
  rw [binary_caps_eq, hL] at hBudget
  let q := (r + 1) / 2 ^ w
  have hSucc : r + 1 = 2 ^ w * q := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hResidue := terminal_seed_remainder_pos he (w := w) (by omega)
  obtain ⟨t, ht, hq, hqCap, hProductCap, hTDiv, hyCong, hzCong⟩ :=
    terminal_cofactor_relations_early hrPrime.two_le hrNo11 hStrictOrder hLink
      hProduct hSucc hResidue hdEq
  have hyLower : (2 : ℕ) ^ w * q ≤ y := by rw [← hSucc]; exact hOrder
  have hTwoPos : 0 < (2 : ℕ) ^ w := Nat.pow_pos (by decide)
  have hSeedEquation : 122 * ((1 + 11 ^ e) / 122) = 1 + 11 ^ e := by
    rcases he with he | he <;> rw [he] <;> decide +kernel
  have hExp : minimumLargeElevenWeightCap2974 j + 1 ≤ e := by
    interval_cases j <;> norm_num [minimumLargeElevenWeightCap2974] <;> omega
  rw [terminal_eleven_weight_eq_at_2974 hSucc hq] at hBudget
  obtain ⟨kMax, hkMax, hkMaxHi, row, hRowWeight, hCheck⟩ :=
    hCoverage hkLo hkHi hj hwFloor hwHi
  have hCap := binary_cap_mono (i := k - j) (l := kMax - j)
    (by omega) (Nat.sub_le_sub_right hkMax j) (by omega)
  have hHigh (smallCap terminalCap : ℕ) (hSmall : W11 ≤ smallCap)
      (hTerminal : padicValNat 11 q ≤ terminalCap) :
      let a := earlyLargeElevenWeightFloor e kMax j smallCap terminalCap
      11 ^ a ∣ earlyTerminalSeedQuotient e w + t ∨
        (q * s * (11 ^ a - 1) ≤ earlyTerminalSeedQuotient e w ∧
          Int.ModEq (11 ^ a) ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
            (earlyTerminalSeedRemainder e w : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ))
            (earlyTerminalSeedQuotient e w : ℤ)) := by
    have hTotal : e ≤ binaryElevenCapForCount2974 (kMax - j) + smallCap + terminalCap +
        padicValNat 11 (y + 1) + padicValNat 11 (z + 1) := by omega
    rcases large_eleven_seed_successor_high_of_equation (k := kMax)
      hExp hSeedEquation hjHi hsPos hsCap hYProduct hTotal with hy | hz
    · exact Or.inl (hyCong hy)
    · exact Or.inr ⟨terminal_cofactor_product_le hTwoPos hProduct hyLower hdEq hz, hzCong hz⟩
  exact refined_cofactor_lattice_row_excludes hCheck hRowWeight hq ht hqCap hProductCap hTDiv
    hsPos hsCap hsOne hJointLo hHigh

#print axioms core45_refined_terminal_cofactor_contradiction

end OMA.Erdos1052Z11RefinedTerminalCofactorAtTwenty
