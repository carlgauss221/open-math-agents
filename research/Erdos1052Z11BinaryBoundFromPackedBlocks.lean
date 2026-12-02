import Erdos1052Z11ElevenSeedCofactorBudgetFromBlocks
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11HighElevenSeedSuccessor2974
import Erdos1052Z11RefinedCofactorBounds
import Erdos1052Z11TerminalBudgetCancelsTheSeed

namespace OMA.Erdos1052Z11BinaryBoundFromPackedBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetFromBlocks (core45_eleven_seed_cofactor_budget_from_blocks)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11HighElevenSeedSuccessor2974 (terminal_eleven_weight_eq_at_2974)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)
open OMA.Erdos1052Z11RefinedCofactorBounds (large_eleven_seed_successor_high_of_equation)
open OMA.Erdos1052Z11TerminalBudgetCancelsTheSeed (binary_terminal_weight_le_of_seed_budget)
open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

/-- For the six-large profile, packed composite binary blocks give a uniform
bound from the combined successor budget, without fixing the eleven exponent. -/
theorem core45_binary_power_le_of_packed_blocks {n b leftBlock rightBlock cap : ℕ}
    {binaryWeightCap : ℕ → ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : 175 ≤ n.factorization 11)
    (hBlocks : (2 ^ padicValNat 2 n + 1) / 5 = leftBlock * rightBlock ∧
      10 ^ 630 < leftBlock ∧ 10 ^ 630 < rightBlock ∧ ¬ leftBlock.Prime ∧ ¬ rightBlock.Prime)
    (hWeights : ∀ {l a c p q r s t : ℕ}, 1 ≤ l → l ≤ 5 →
      ((a = leftBlock ∧ c = rightBlock) ∨ (a = rightBlock ∧ c = leftBlock)) →
      a = p * s → c = q * r * t → s ≤ 10 ^ (45 * l) → 0 < t →
      (l = 1 → t = 1) → 10 ^ 45 < q → 10 ^ 45 < r →
      80 + padicValNat 11 (p + 1) + padicValNat 11 (q + 1) +
        padicValNat 11 (r + 1) ≤ binaryWeightCap l)
    (hCap : ∀ l j, 1 ≤ l → l + j ≤ 5 → binaryWeightCap l + minimumLargeElevenWeightCap2974 j ≤ cap) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 1 ≤ L.card → L.card + J.card ≤ 5 →
      2 ^ (m - 384) ≤ 11 ^ cap * (2 ^ 14 * 10 ^ 503) := by
  intro P T G S m e N L J hCount hG hOne hLLo hPacking
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  let j := J.card
  let l := L.card
  change 1 ≤ l at hLLo
  change l + j ≤ 5 at hPacking
  have hLHi : l ≤ 5 := by omega
  have hj : j ≤ 4 := by omega
  obtain ⟨r, hrN, y, hy, hOrder, hLink, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  change r ∈ N at hrN
  have hN : N = {r} := by
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hOne
    rw [ht] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrN).1).1
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hrT).1
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hrP))
  have hrEleven : r ≠ 11 := by simpa using (Finset.mem_filter.mp hrP).2
  have hCoprime : Nat.Coprime 11 r :=
    (show (11 : ℕ).Prime by decide).coprime_iff_not_dvd.mpr (by
      intro hDvd
      rcases (Nat.dvd_prime hrPrime).mp hDvd with hEq | hEq
      · omega
      · exact hrEleven hEq.symm)
  obtain ⟨hyG, hySeed⟩ := Finset.mem_filter.mp hy
  obtain ⟨d, hProduct⟩ := hySeed
  obtain ⟨hJoint, z, hzG, hdEq, hBudget⟩ :=
    core45_eleven_seed_cofactor_budget_from_blocks h hS hm4 he4 hb hCore hBlocks hWeights
      hCount hG hOne hLLo hLHi hN hyG hProduct
  change 2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 at hJoint
  have hzLarge : (10 : ℕ) ^ 45 < z := (Finset.mem_filter.mp hzG).2
  have hzPos : 0 < z := (Nat.zero_le _).trans_lt hzLarge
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
  change (1 + 11 ^ e) / 122 = y * d at hProduct
  have hY : (1 + 11 ^ e) / 122 = y * z * s := by
    simpa only [hdEq, Nat.mul_assoc] using hProduct
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeedEquation : 122 * ((1 + 11 ^ e) / 122) = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  change 175 ≤ e at he
  have hExp : minimumLargeElevenWeightCap2974 j + 1 ≤ e := by
    interval_cases j <;> norm_num [minimumLargeElevenWeightCap2974] <;> omega
  let w := padicValNat 2 (r + 1)
  let q := (r + 1) / 2 ^ w
  let v := padicValNat 11 q
  have hSucc : r + 1 = 2 ^ w * q := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hZero
    rw [hZero, Nat.mul_zero] at hSucc
    exact (Nat.succ_ne_zero r) hSucc
  let c := binaryWeightCap l + W11
  let budget := c + minimumLargeElevenWeightCap2974 j
  let a := earlyLargeElevenWeightFloor e j j c v
  change e ≤ binaryWeightCap l + W11 + padicValNat 11 (r + 1) +
    padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
  rw [terminal_eleven_weight_eq_at_2974 hSucc hq] at hBudget
  have hTotal : e ≤ binaryElevenCapForCount2974 (j - j) + c + v +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1) := by
    simpa only [Nat.sub_self, binaryElevenCapForCount2974, Nat.zero_add, c, v] using hBudget
  have hHigh : (11 : ℕ) ^ a ∣ y + 1 ∨ (11 : ℕ) ^ a ∣ z + 1 :=
    large_eleven_seed_successor_high_of_equation hExp hSeedEquation hj hsPos hsCap hY hTotal
  have hSums : e ≤ budget + (a + v) := by
    simp only [budget, a, earlyLargeElevenWeightFloor, Nat.sub_self, binaryElevenCapForCount2974,
      Nat.sub_zero]
    omega
  have hSeed : 122 * (y * z * s) = 1 + 11 ^ e := hY ▸ hSeedEquation
  have hwLe := binary_terminal_weight_le_of_seed_budget hrPrime.pos hzPos hsPos hOrder hLink
    hCoprime hSucc (show (11 : ℕ) ^ v ∣ q from pow_padicValNat_dvd) hSeed hHigh hSums
  have hBudgetLe : budget ≤ cap + W11 := by
    have h := hCap l j hLLo hPacking
    dsimp only [budget, c]
    omega
  have hwCap := hwLe.trans (Nat.pow_le_pow_right (by decide) hBudgetLe)
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hWeight
  rw [hG, hOne, hN, Finset.sum_singleton] at hWeight
  change m = W + (6 - 1) + w + 379 at hWeight
  have hmEq : m - 384 = W + w := by omega
  calc
    2 ^ (m - 384) = 2 ^ W * 2 ^ w := by rw [hmEq, pow_add]
    _ ≤ 2 ^ W * 11 ^ (cap + W11) := Nat.mul_le_mul_left _ hwCap
    _ = 11 ^ cap * (2 ^ W * 11 ^ W11) := by rw [pow_add]; ac_rfl
    _ ≤ 11 ^ cap * (2 ^ 14 * 10 ^ 503) := Nat.mul_le_mul_left _ hJoint

#print axioms core45_binary_power_le_of_packed_blocks

end OMA.Erdos1052Z11BinaryBoundFromPackedBlocks
