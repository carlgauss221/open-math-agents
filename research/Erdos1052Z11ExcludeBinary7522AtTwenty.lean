import Erdos1052Z11BinaryCasesAfter3566
import Erdos1052Z11SmallSeedPackingAt7522
import Erdos1052Z11Binary7522Blocks
import Erdos1052Z11BinaryBlockWeightsAt7522
import Erdos1052Z11TerminalSizeChecks7522
import Erdos1052Z11ElevenSeedCofactorBudgetFromBlocks
import Erdos1052Z11RefinedCofactorBounds
import Erdos1052Z11TerminalCofactorRelationsEarly
import Erdos1052Z11HighElevenSeedSuccessor2974

namespace OMA.Erdos1052Z11ExcludeBinary7522AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryCasesAfter3566 (core45_binary_cases_of_late_eleven_at_twenty)
open OMA.Erdos1052Z11SmallSeedPackingAt7522 (core45_small_seed_packing_at_7522)
open OMA.Erdos1052Z11Binary7522Blocks (binary7522_sophie_blocks)
open OMA.Erdos1052Z11BinaryBlockWeightsAt7522
open OMA.Erdos1052Z11TerminalSizeChecks7522
open OMA.Erdos1052Z11TerminalCutsAfter3566 (terminalCutAfter3566)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetFromBlocks (core45_eleven_seed_cofactor_budget_from_blocks)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)
open OMA.Erdos1052Z11HighElevenSeedSuccessor2974 (terminal_eleven_weight_eq_at_2974)
open OMA.Erdos1052Z11RefinedCofactorBounds (large_eleven_seed_successor_high_of_equation)
open OMA.Erdos1052Z11TerminalCofactorRelationsEarly (terminal_cofactor_relations_early)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 11000

/-- The terminal size bound excludes 7522 for the three remaining eleven exponents. -/
theorem core45_binary_exponent_ne_7522_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 ∈ ([3722, 3746, 3778] : List ℕ)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → m ≠ 7522 := by
  intro P T G m e N hCount hG hOne hm7522
  have heCases : e = 3722 ∨ e = 3746 ∨ e = 3778 := by
    change e ∈ ([3722, 3746, 3778] : List ℕ) at he
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  obtain ⟨_, hkHi, hLLo, _, hLJK, hW, _, hW2, hW3, hW4, hW5, r, hrN, _, hmEq⟩ :=
    core45_small_seed_packing_at_7522 h hS hm4 he4 hb hCore he hm7522 hCount hG hOne
  let k := K.card
  let j := J.card
  let w := padicValNat 2 (r + 1)
  change k ≤ 5 at hkHi
  change 1 ≤ L.card at hLLo
  change L.card + j = k at hLJK
  change W ≤ 863 at hW
  change (2 ≤ k → W ≤ 734) at hW2
  change (3 ≤ k → W ≤ 609) at hW3
  change (4 ≤ k → W ≤ 480) at hW4
  change (5 ≤ k → W ≤ 332) at hW5
  change N = {r} at hrN
  change m = W + 384 + w at hmEq
  have hkLo : 1 ≤ k := by omega
  have hj : j < k := by omega
  have hjHi : j ≤ 4 := by omega
  have hLHi : L.card ≤ 5 := by omega
  have hWCap : W ≤ smallBinaryWeightCap7522 k := by
    interval_cases k <;> simp only [smallBinaryWeightCap7522] <;> omega
  have hWEq : W = 7138 - w := by omega
  obtain ⟨_, _, r', hr'N, hwRaw, _⟩ :=
    core45_binary_cases_of_late_eleven_at_twenty h hS hm4 he4 hb hCore heCases hCount hG hOne
  change N = {r'} at hr'N
  have hrEq := Finset.singleton_inj.mp (hr'N.symm.trans hrN)
  subst r'
  have hCutEq : terminalCutAfter3566 e = terminalWeightCut7522 e := by
    rcases heCases with he | he | he <;> rw [he] <;> rfl
  change w < terminalCutAfter3566 e at hwRaw
  have hwHi : w < terminalWeightCut7522 e := hCutEq ▸ hwRaw
  have hChecked := terminal_size_check_7522 heCases hkLo hkHi hj (by omega : 7138 - smallBinaryWeightCap7522 k ≤ w) hwHi

  have hBlocks : (2 ^ padicValNat 2 n + 1) / 5 = binary7522Plus * binary7522Minus ∧
      10 ^ 630 < binary7522Plus ∧ 10 ^ 630 < binary7522Minus ∧
      ¬ binary7522Plus.Prime ∧ ¬ binary7522Minus.Prime := by
    change (2 ^ m + 1) / 5 = binary7522Plus * binary7522Minus ∧ _
    rw [hm7522]
    obtain ⟨hEq, hPlus, hMinus, hnPlus, hnMinus⟩ := binary7522_sophie_blocks
    exact ⟨hEq.symm, hPlus, hMinus, hnPlus, hnMinus⟩
  have hWeights {l a b p q r s t : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 5)
      (hOrientation : (a = binary7522Plus ∧ b = binary7522Minus) ∨
        (a = binary7522Minus ∧ b = binary7522Plus))
      (ha : a = p * s) (hb : b = q * r * t) (hs : s ≤ 10 ^ (45 * l)) (ht : 0 < t)
      (_ : l = 1 → t = 1) (hq : 10 ^ 45 < q) (hr : 10 ^ 45 < r) :
      80 + padicValNat 11 (p + 1) + padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤
        binary7522WeightCap l := by
    exact binary_7522_block_weights_le hl hl' (hOrientation.elim Or.inr Or.inl) ha hb hs ht hq hr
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
    core45_eleven_seed_cofactor_budget_from_blocks h hS hm4 he4 hb hCore hBlocks hWeights
      hCount hG hOne hLLo hLHi hrN hyG hProduct
  change 2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 at hJoint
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
  change earlyElevenSeed e = y * d at hProduct
  have hYProduct : earlyElevenSeed e = y * z * s := by
    simpa only [hdEq, Nat.mul_assoc] using hProduct
  have hL : L.card = k - j := by omega
  change e ≤ binary7522WeightCap L.card + W11 + padicValNat 11 (r + 1) +
    padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
  rw [hL] at hBudget
  let q := (r + 1) / 2 ^ w
  have hSucc : r + 1 = 2 ^ w * q := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hOdd : ¬ 2 ∣ earlyElevenSeed e := by
    rcases heCases with he | he | he <;> rw [he] <;> decide +kernel
  have hResidue : 0 < earlyTerminalSeedRemainder e w := by
    apply Nat.pos_of_ne_zero
    intro hZero
    exact hOdd ((pow_dvd_pow 2 (by omega : 1 ≤ w)).trans (Nat.dvd_of_mod_eq_zero hZero))
  have hSeedEq : 122 * ((1 + 11 ^ e) / 122) = 1 + 11 ^ e := by
    rcases heCases with he | he | he <;> rw [he] <;> decide +kernel
  have hExp : minimumLargeElevenWeightCap2974 j + 1 ≤ e := by
    interval_cases j <;> norm_num [minimumLargeElevenWeightCap2974] <;> omega
  obtain ⟨t, ht, hq, hqCap, hProductCap, _, hyCong, _⟩ :=
    terminal_cofactor_relations_early hrPrime.two_le hrNo11 hStrictOrder hLink
      hProduct hSucc hResidue hdEq
  have hW11Pow : 11 ^ W11 ≤ (2 ^ 14 * 10 ^ 503) / 2 ^ (7138 - w) := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_comm, ← hWEq]
    exact hJoint
  have hW11Le : W11 ≤ smallElevenWeightCap7522 w :=
    Nat.le_log_of_pow_le (by decide) hW11Pow
  have hq11Pow : (11 : ℕ) ^ padicValNat 11 q ≤ q :=
    Nat.le_of_dvd hq pow_padicValNat_dvd
  have hq11Le : padicValNat 11 q ≤ terminalElevenWeightCap7522 e w :=
    Nat.le_log_of_pow_le (by decide) (hq11Pow.trans hqCap)
  let l := k - j
  have hlLo : 1 ≤ l := by omega
  have hlHi : l ≤ 5 := by omega
  have hCapEq : binary7522WeightCap l = binaryElevenCapForCount7522 l := by
    interval_cases l <;> decide
  have hCapLe : binaryElevenCapForCount2974 l ≤ binary7522WeightCap l := by
    interval_cases l <;> decide
  have hMinimum : minimumLargeElevenWeightCap2974 j = 43 * j + 2 := by
    interval_cases j <;> decide
  let adjustment := binary7522WeightCap l - binaryElevenCapForCount2974 l
  let smallCap := smallElevenWeightCap7522 w
  let qCap := terminalElevenWeightCap7522 e w
  rw [terminal_eleven_weight_eq_at_2974 hSucc hq] at hBudget
  have hTotal : e ≤ binaryElevenCapForCount2974 l + (smallCap + adjustment) + qCap +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1) := by
    change W11 ≤ smallCap at hW11Le
    change padicValNat 11 q ≤ qCap at hq11Le
    change e ≤ binary7522WeightCap l + W11 + padicValNat 11 q +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
    dsimp only [adjustment]
    omega
  have hHigh := large_eleven_seed_successor_high_of_equation (k := k)
    hExp hSeedEq hjHi hsPos hsCap hYProduct hTotal
  have hFloorEq : earlyLargeElevenWeightFloor e k j (smallCap + adjustment) qCap =
      largeElevenWeightFloor7522 e k j smallCap qCap := by
    change e - binaryElevenCapForCount2974 l - (smallCap + adjustment) - qCap -
      minimumLargeElevenWeightCap2974 j = e - binaryElevenCapForCount7522 l -
      smallCap - qCap - (43 * j + 2)
    rw [hMinimum, ← hCapEq]
    dsimp only [adjustment]
    omega
  rw [hFloorEq] at hHigh
  rcases hChecked with hZero | hSize
  · omega
  rcases hHigh with hy | hz
  · have htLe : t ≤ earlyTerminalCorrectionProductCap e w := by
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left t (Nat.succ_le_of_lt hq)).trans hProductCap
    have hDiv := hyCong hy
    have hPos : 0 < earlyTerminalSeedQuotient e w + t :=
      ht.trans_le (Nat.le_add_left _ _)
    exact hSize.not_ge ((Nat.le_of_dvd hPos hDiv).trans
      (Nat.add_le_add_left (htLe.trans (le_max_left _ _)) _))
  · have hAPos : 0 < (2 : ℕ) ^ w := Nat.pow_pos (by decide)
    have hyBound : (2 : ℕ) ^ w ≤ y := calc
      _ ≤ 2 ^ w * q := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ w) (Nat.succ_le_of_lt hq)
      _ = r + 1 := hSucc.symm
      _ ≤ y := hOrder
    have hdCap : d ≤ earlyTerminalSeedQuotient e w := by
      change d ≤ earlyElevenSeed e / 2 ^ w
      apply (Nat.le_div_iff_mul_le hAPos).mpr
      rw [hProduct, Nat.mul_comm d]
      exact Nat.mul_le_mul_right d hyBound
    have hzLeD : z ≤ d := by
      rw [hdEq]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left z (Nat.succ_le_of_lt hsPos)
    have hzCap := hzLeD.trans hdCap
    have hzSucc : z + 1 ≤ earlyTerminalSeedQuotient e w + 1 := Nat.succ_le_succ hzCap
    have hMax : earlyTerminalSeedQuotient e w + 1 ≤
        earlyTerminalSeedQuotient e w + max (earlyTerminalCorrectionProductCap e w) 1 :=
      Nat.add_le_add_left (le_max_right _ _) _
    exact hSize.not_ge ((Nat.le_of_dvd (Nat.succ_pos z) hz).trans (hzSucc.trans hMax))

#print axioms core45_binary_exponent_ne_7522_at_twenty

end OMA.Erdos1052Z11ExcludeBinary7522AtTwenty
