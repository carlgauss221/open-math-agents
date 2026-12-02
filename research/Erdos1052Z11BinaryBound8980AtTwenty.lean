import Erdos1052Z11ElevenExponentAtLeast4000AtTwenty
import Erdos1052Z11UpperBinarySophieChecks
import Erdos1052Z11ElevenSeedCofactorBudgetFromUnpackedBlocks
import Erdos1052Z11EarlyBinaryBlockWeights
import Erdos1052Z11ElevenSeedSmallSuccessorWeight
import Erdos1052Z11TerminalBudgetCancelsTheSeed
import Erdos1052Z11HighElevenSeedSuccessor2974
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Log

namespace OMA.Erdos1052Z11BinaryBound8980AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11ElevenExponentAtLeast4000AtTwenty (core45_single_large_nonseed_eleven_ge_4000_at_twenty)
open OMA.Erdos1052Z11UpperBinarySophieChecks (upper_binary_sophie_checks)
open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB UpperSophieBlockChecks)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors (core45_single_nonseed_binary_catalog_after_divisors)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetFromUnpackedBlocks (core45_eleven_seed_cofactor_budget_from_unpacked_blocks)
open OMA.Erdos1052Z11ElevenSeedSmallSuccessorWeight (one_eleven_successor_weight_le)
open OMA.Erdos1052Z11TerminalBudgetCancelsTheSeed (binary_terminal_weight_le_of_seed_budget)
open OMA.Erdos1052Z11HighElevenSeedSuccessor2974 (terminal_eleven_weight_eq_at_2974)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private single_factor_weight_lt two_factor_weights_le from Erdos1052Z11EarlyBinaryBlockWeights

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 40000

/-- The combined successor budget bounds the binary exponent by 8980 in both
45-prime cores with six large exterior primes and one large nonseed. -/
theorem core45_single_large_nonseed_binary_le_8980_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → m ≤ 8980 := by
  intro P T G m e N hCount hG hOne
  by_contra! hmLarge
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L := S.filter (fun p => p ∣ X)
  let J := S.filter (fun p => p ∣ Y)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  let j := J.card
  let l := L.card
  let half := m / 2
  have hRemainder : m % 4 = 2 := hm4
  have hmEq : 2 * half = m := by dsimp only [half]; omega
  have hHalf : 4490 < half := by omega
  have hCat := (core45_single_nonseed_binary_catalog_after_divisors h hS hm4 he4 hb hCore
    hCount hG hOne).1
  let A := upperBinarySophieA half
  let B := upperBinarySophieB half
  have hChecks : (2 ^ (2 * half) + 1) / 5 = A * B ∧
      UpperSophieBlockChecks half A ∧ UpperSophieBlockChecks half B :=
    upper_binary_sophie_checks hCat hHalf
  obtain ⟨hX, hA, hB⟩ := hChecks
  rw [hmEq] at hX
  have hBlocks : X = A * B ∧ 10 ^ 630 < A ∧ 10 ^ 630 < B := ⟨hX, hA.1, hB.1⟩
  let u := Nat.log 11 (2 ^ (half + 3))
  let binaryWeightCap (k : ℕ) := 80 + (44 * k + 1) + u
  have hWeights {k a c p q r s t : ℕ} (hk : k ≤ 14)
      (hOrientation : (a = A ∧ c = B) ∨ (a = B ∧ c = A))
      (ha : a = p * s) (hc : c = q * r * t) (hs : s ≤ 10 ^ (45 * k)) (ht : 0 < t)
      (hq : 10 ^ 45 < q) (hr : 10 ^ 45 < r) :
      80 + padicValNat 11 (p + 1) + padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤
        binaryWeightCap k := by
    have hCheck : UpperSophieBlockChecks half a ∧ UpperSophieBlockChecks half c := by
      rcases hOrientation with ⟨ha', hc'⟩ | ⟨ha', hc'⟩
      · exact ⟨ha'.symm ▸ hA, hc'.symm ▸ hB⟩
      · exact ⟨ha'.symm ▸ hB, hc'.symm ▸ hA⟩
    obtain ⟨hPos, hGap⟩ := hCheck.1.2.2 k hk
    have hSingle := single_factor_weight_lt ha hs hPos hGap
    have hcSize : 4 * c < 11 ^ (u + 1) :=
      hCheck.2.2.1.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
    have hPair := two_factor_weights_le hc (Nat.zero_lt_of_lt hq) (Nat.zero_lt_of_lt hr) ht hcSize
    dsimp only [binaryWeightCap]
    omega
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmallCount : S.card ≤ 14 := by omega
  have hCoprimeSeeds : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hLJ : Disjoint L J := Finset.disjoint_left.mpr fun p hpL hpJ => by
    obtain ⟨hpS, hpX⟩ := Finset.mem_filter.mp hpL
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).1
    have hpPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
    have hpY := (Finset.mem_filter.mp hpJ).2
    have hpOne := Nat.dvd_gcd hpX hpY
    rw [hCoprimeSeeds.gcd_eq_one] at hpOne
    exact hpPrime.ne_one (Nat.dvd_one.mp hpOne)
  have hUnion : L ∪ J ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hCounts : l + j ≤ 14 := by
    have hUnionCard := (Finset.card_le_card hUnion).trans hSmallCount
    rw [Finset.card_union_of_disjoint hLJ] at hUnionCard
    exact hUnionCard
  have heLower : 4000 ≤ e := core45_single_large_nonseed_eleven_ge_4000_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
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
    core45_eleven_seed_cofactor_budget_from_unpacked_blocks h hS hm4 he4 hb hCore hBlocks hWeights
      hCount hG hOne hN hyG hProduct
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
  have hsCap : s ≤ 10 ^ (45 * j) := calc
    s ≤ ∏ _p ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _p hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp : _ ∈ S)).2
    _ = 10 ^ (45 * j) := by simp only [Finset.prod_const, ← pow_mul, j]
  change Y = y * d at hProduct
  have hY : Y = y * z * s := by simpa only [hdEq, Nat.mul_assoc] using hProduct
  have hEParity : e % 4 = 2 := he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index hEParity (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * (y * z * s) = 1 + 11 ^ e := hY ▸ Nat.mul_div_cancel' h122
  let aSmall := 44 * j + 2
  have hScale : (10 : ℕ) ^ (45 * j) ≤ 11 ^ (44 * j) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) j
  have hSmallPower : 122 * s - 1 < 11 ^ (aSmall + 1) := calc
    122 * s - 1 ≤ 122 * s := Nat.sub_le _ _
    _ ≤ 122 * 11 ^ (44 * j) := Nat.mul_le_mul_left 122 (hsCap.trans hScale)
    _ < 11 ^ 3 * 11 ^ (44 * j) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    _ = 11 ^ (aSmall + 1) := by rw [← pow_add]; congr 1; dsimp only [aSmall]; omega
  have haSmall : aSmall + 1 ≤ e := by dsimp only [aSmall]; omega
  have hSmall := one_eleven_successor_weight_le haSmall hsPos hSmallPower hSeed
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
  let budget := binaryWeightCap l + W11 + aSmall
  let a := e - budget - v
  change e ≤ binaryWeightCap l + W11 + padicValNat 11 (r + 1) +
    padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
  rw [terminal_eleven_weight_eq_at_2974 hSucc hq] at hBudget
  change e ≤ binaryWeightCap l + W11 + v + padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hBudget
  have hHigh : (11 : ℕ) ^ a ∣ y + 1 ∨ (11 : ℕ) ^ a ∣ z + 1 := by
    dsimp only [a, budget]
    rcases hSmall with hYSmall | hZSmall
    · exact Or.inr ((pow_dvd_pow 11 (by omega)).trans pow_padicValNat_dvd)
    · exact Or.inl ((pow_dvd_pow 11 (by omega)).trans pow_padicValNat_dvd)
  have hSums : e ≤ budget + (a + v) := by dsimp only [a]; omega
  have hwLe := binary_terminal_weight_le_of_seed_budget hrPrime.pos hzPos hsPos hOrder hLink
    hCoprime hSucc (show (11 : ℕ) ^ v ∣ q from pow_padicValNat_dvd) hSeed hHigh hSums
  have hBudgetLe : budget ≤ 699 + u + W11 := by
    dsimp only [budget, binaryWeightCap, aSmall]
    omega
  have hwCap := hwLe.trans (Nat.pow_le_pow_right (by decide) hBudgetLe)
  have hu : (11 : ℕ) ^ u ≤ 2 ^ (half + 3) := Nat.pow_log_le_self 11 (by positivity)
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hWeight
  rw [hG, hOne, hN, Finset.sum_singleton] at hWeight
  change m = W + (6 - 1) + w + 379 at hWeight
  have hmWeight : m - 384 = W + w := by omega
  have hmHalf : m - 384 = half + (half - 384) := by omega
  let bound : ℕ := 11 ^ 699 * 2 ^ 17 * 10 ^ 503
  have hProductBound : 2 ^ (m - 384) ≤ 2 ^ half * bound := calc
    2 ^ (m - 384) = 2 ^ W * 2 ^ w := by rw [hmWeight, pow_add]
    _ ≤ 2 ^ W * 11 ^ (699 + u + W11) := Nat.mul_le_mul_left _ hwCap
    _ = (11 ^ 699 * 11 ^ u) * (2 ^ W * 11 ^ W11) := by simp only [pow_add]; ac_rfl
    _ ≤ (11 ^ 699 * 2 ^ (half + 3)) * (2 ^ 14 * 10 ^ 503) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hJoint
    _ = 2 ^ half * bound := by
      dsimp only [bound]
      rw [pow_add]
      have hConstant : (2 : ℕ) ^ 3 * 2 ^ 14 = 2 ^ 17 := by decide +kernel
      rw [← hConstant]
      ac_rfl
  rw [hmHalf, pow_add] at hProductBound
  have hReduced : 2 ^ (half - 384) ≤ bound :=
    Nat.le_of_mul_le_mul_left hProductBound (Nat.pow_pos (by decide))
  have hMin : (2 : ℕ) ^ 4107 ≤ 2 ^ (half - 384) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (show bound < 2 ^ 4107 by decide +kernel).not_ge (hMin.trans hReduced)

#print axioms core45_single_large_nonseed_binary_le_8980_at_twenty

end OMA.Erdos1052Z11BinaryBound8980AtTwenty
