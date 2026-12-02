import Erdos1052Z11BinaryPowerFromCofactorBudget
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ElevenSeedCofactorBudgetTwoBinaryCases
import Erdos1052Z11SmallSeedPackingInElevenRange
import Mathlib.Tactic.IntervalCases

/-! The two remaining binary exponents require at least three small seed factors. -/

namespace OMA.Erdos1052Z11TwoBinarySeedBudgetAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryPowerFromCofactorBudget (binary_power_le_of_cofactor_budget)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11DividedLatticeData2974
  (minimumLargeElevenWeightCap2974 smallElevenSeedProductCap2974)
open OMA.Erdos1052Z11EarlyBinaryBlockWeights (earlyBinaryWeightCap)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetTwoBinaryCases (core45_eleven_seed_cofactor_budget_two_binary_cases)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11SmallSeedPackingInElevenRange (core45_small_seed_packing_in_eleven_range)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

private theorem eleven_cofactor_caps {j : ℕ} (hj : j ≤ 4) :
    minimumLargeElevenWeightCap2974 j + 1 ≤ 4282 ∧
      122 * smallElevenSeedProductCap2974 j - 1 < 11 ^ (minimumLargeElevenWeightCap2974 j + 1) := by
  interval_cases j <;> decide +kernel

private theorem seed_count_bounds {l j : ℕ} (hl : 1 ≤ l) (hPacking : l + j ≤ 5)
    (hBudget : 939 ≤ earlyBinaryWeightCap l + minimumLargeElevenWeightCap2974 j) :
    3 ≤ l + j ∧ (l = 1 → 3 ≤ j) := by
  have hlHi : l ≤ 5 := by omega
  have hjHi : j ≤ 4 := by omega
  interval_cases l <;> interval_cases j <;>
    simp [earlyBinaryWeightCap, minimumLargeElevenWeightCap2974] at hBudget ⊢

/-- The cofactor budget forces three small seed factors and bounds the terminal successor weight. -/
theorem core45_two_binary_seed_budget_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 4282 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 86038)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let L := S.filter (fun p => p ∣ X)
    let J := S.filter (fun p => p ∣ Y)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      939 ≤ earlyBinaryWeightCap L.card + minimumLargeElevenWeightCap2974 J.card ∧
      3 ≤ K.card ∧ (L.card = 1 → 3 ≤ J.card) ∧ W ≤ 609 ∧
      ∃ r, N = {r} ∧ 4321 ≤ padicValNat 2 (r + 1) ∧ m = W + 384 + padicValNat 2 (r + 1) := by
  intro P T S G m e X Y L J K N W hCount hG hOne
  have hmPacked : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522 :=
    hmCases.imp id Or.inl
  obtain ⟨_, hKCap, hLLo, _, hK, _, _, _, hWThree, _, _, r, hSingleton, hmEq⟩ :=
    core45_small_seed_packing_in_eleven_range h hS hm4 he4 hb hCore heLo heHi hmPacked hCount hG hOne
  change L.card + J.card = K.card at hK
  change K.card ≤ 5 at hKCap
  change 1 ≤ L.card at hLLo
  change N = {r} at hSingleton
  change m = W + 384 + padicValNat 2 (r + 1) at hmEq
  have hPacking : L.card + J.card ≤ 5 := hK.trans_le hKCap
  have hLHi : L.card ≤ 5 := by omega
  have hjHi : J.card ≤ 4 := by omega
  obtain ⟨r', hr'N, y, hy, hOrder, hLink, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  change r' ∈ N at hr'N
  have hrEq : r' = r := by simpa only [hSingleton, Finset.mem_singleton] using hr'N
  subst r'
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hr'N).1).1
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hrT).1
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hrP))
  have hrEleven : r ≠ 11 := by simpa using (Finset.mem_filter.mp hrP).2
  have hrCoprime : Nat.Coprime 11 r :=
    (show (11 : ℕ).Prime by decide).coprime_iff_not_dvd.mpr (by
      intro hDvd
      rcases (Nat.dvd_prime hrPrime).mp hDvd with hEq | hEq
      · omega
      · exact hrEleven hEq.symm)
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  change y ∣ Y at hyY
  obtain ⟨d, hYProduct⟩ := hyY
  obtain ⟨hJoint, z, hzG, hdEq, hBudget⟩ :=
    core45_eleven_seed_cofactor_budget_two_binary_cases h hS hm4 he4 hb hCore hmCases
      hCount hG hOne hLLo hLHi hSingleton hyG hYProduct
  let B := earlyBinaryWeightCap L.card
  let minimumWeight := minimumLargeElevenWeightCap2974 J.card
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  let s := ∏ p ∈ J, p
  change d = z * s at hdEq
  change 2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 at hJoint
  change e ≤ B + W11 + padicValNat 11 (r + 1) + padicValNat 11 (y + 1) +
    padicValNat 11 (z + 1) at hBudget
  have hsPos : 0 < s := Finset.prod_pos fun p hp => by
    have hpT : p ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp)
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    exact (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))).pos
  have hsCap : s ≤ smallElevenSeedProductCap2974 J.card := calc
    s ≤ ∏ _p ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _p hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp : _ ∈ S)).2
    _ = smallElevenSeedProductCap2974 J.card := by
      simp only [Finset.prod_const, ← pow_mul, smallElevenSeedProductCap2974]
  have hzPos : 0 < z := Nat.zero_lt_of_lt (Finset.mem_filter.mp hzG).2
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeedEquation : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hCofactor : Y = y * z * s := by simpa only [hdEq, Nat.mul_assoc] using hYProduct
  have hSeed : 122 * (y * z * s) = 1 + 11 ^ e := hCofactor ▸ hSeedEquation
  have hExp : minimumWeight + 1 ≤ e := (eleven_cofactor_caps hjHi).1.trans heLo
  have hBound : 122 * s - 1 < 11 ^ (minimumWeight + 1) :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 122 hsCap) 1).trans_lt (eleven_cofactor_caps hjHi).2
  let w := padicValNat 2 (r + 1)
  let q := (r + 1) / 2 ^ w
  have hSucc : r + 1 = 2 ^ w * q := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (show 2 ^ w ∣ r + 1 from pow_padicValNat_dvd)).symm
  have hPower := binary_power_le_of_cofactor_budget hrPrime.pos hzPos hsPos hOrder hLink
    hrCoprime hSucc hSeed hExp hBound hJoint hBudget
  change m = 5314 ∨ m = 5318 at hmCases
  have hBase : 4930 ≤ W + w := by dsimp only [w]; omega
  have hLower : 939 ≤ B + minimumWeight := by
    by_contra! hSmall
    have hUpper : B + minimumWeight ≤ 938 := by omega
    have hContradiction : (2 : ℕ) ^ 4930 ≤ 11 ^ 938 * (2 ^ 14 * 10 ^ 503) := calc
      _ ≤ 2 ^ (W + w) := Nat.pow_le_pow_right (by decide) hBase
      _ ≤ 11 ^ (B + minimumWeight) * (2 ^ 14 * 10 ^ 503) := hPower
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hUpper)
    exact (by decide +kernel : 11 ^ 938 * (2 ^ 14 * 10 ^ 503) < (2 : ℕ) ^ 4930).not_ge hContradiction
  obtain ⟨hMinCount, hOneBinary⟩ := seed_count_bounds hLLo hPacking hLower
  have hKMin : 3 ≤ K.card := hK ▸ hMinCount
  have hW : W ≤ 609 := hWThree hKMin
  exact ⟨hLower, hKMin, hOneBinary, hW, r, hSingleton, by omega, hmEq⟩

#print axioms core45_two_binary_seed_budget_at_twenty

end OMA.Erdos1052Z11TwoBinarySeedBudgetAtTwenty
