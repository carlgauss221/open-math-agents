import Erdos1052Z11SevenLargeSingleNonseedRankedBinary
import Erdos1052Z11SevenLargeTwoNonseedsLowEleven
import Erdos1052Z11MixedDenominatorExteriorPrefix
import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenLargeFourNonseedWeightRank

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeSingleNonseedRankedBinary (core45_binary_lt_with_nonbinary_outside_prefix)
open OMA.Erdos1052Z11SevenLargeTwoNonseedsLowEleven (core45_two_nonseed_suffix_weight_le_of_eleven_seed_bound)
open OMA.Erdos1052Z11MixedDenominatorExteriorPrefix (exists_mixed_denominator_exterior_prefix)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private W from Erdos1052Z11Without240283
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- A sufficiently large binary exponent forces three nonseeds outside the
bounded exterior prefix, even when the eleven power occupies a prefix rank. -/
theorem core45_four_nonseed_binary_lt_of_weighted_ranks
    {n b M L smallWeight weightTwo weightThree weightFour ell cut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    let offset := 382 + smallWeight
    T.card ≤ 20 → G.card = 7 → N.card = 4 →
    (∏ p ∈ S, p) ≤ M → (∏ p ∈ K, p) ≤ 10 ^ 180 →
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight →
    1022 * (10 ^ 194 * M) < L → L ^ 8 ≤ (2 : ℕ) ^ cut → 5006 ≤ cut →
    Y < 2 ^ (ell + 1) →
    2 ^ 2 * L ^ 12 < 2 ^ (weightTwo + 1) →
    2 ^ 3 * L ^ 14 < 2 ^ (weightThree + 1) →
    2 ^ 4 * L ^ 15 < 2 ^ (weightFour + 1) →
    offset + weightFour < cut →
    offset + weightThree + (cut / 4 + 5) < cut →
    offset + weightThree + ell < cut →
    offset + weightTwo + (cut / 2 + 9) < cut →
    offset + weightTwo + (cut / 4 + 5 + ell) < cut →
    5 * (10 ^ 180 * L ^ 8) < 2 ^ (2 * (cut / 4)) →
    m < cut := by
  intro P T S G m e Y N K offset hCount hG hN hSProd hKProd hW hScale hBinCut hCutLo hY
    hWeightTwo hWeightThree hWeightFour hZeroCut hOneBinCut hOneElevenCut hTwoBinCut hTwoElevenCut hBlockCut
  by_contra! hm
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let R := ∏ p ∈ coreWith2179742219647188991 b ∪ S, W p
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  change e % 4 = 2 at he4
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hQNotG : (11 : ℕ) ^ e ∉ G := by
    intro hQ
    have hPower := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) (hPrime _ hQ)).mp rfl).2
    omega
  obtain ⟨hDSize, hDPos, hRPos, hDen, hBal⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hDSize
  change R.den ≤ 10 ^ 194 * M at hDen
  have hD9 : D.card = 9 := by rw [hDSize, hG]
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hLocalScale : 1022 * R.den < L := (Nat.mul_le_mul_left _ hDen).trans_lt hScale
  have hBinLarge : L ^ 8 ≤ (2 : ℕ) ^ m :=
    hBinCut.trans (Nat.pow_le_pow_right Nat.zero_lt_two hm)
  obtain ⟨U, hUG, hUCard, _, hOrder, hProducts⟩ :=
    exists_mixed_denominator_exterior_prefix hD9 hDPos hRPos hLocalScale hBal hBinLarge hQNotG
  let F := N \ U
  have hFN : F ⊆ N := Finset.sdiff_subset
  have hOut : F ⊆ G \ U := fun p hp =>
    Finset.mem_sdiff.mpr ⟨hNG (hFN hp), (Finset.mem_sdiff.mp hp).2⟩
  have hUp (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ N) (hpq : p < q) : q ∈ F :=
    Finset.mem_sdiff.mpr ⟨hq, fun hqU => hpq.not_gt (hOrder q hqU p (hOut hp))⟩
  have hCards : F.card + (N ∩ U).card = 4 := by
    rw [← hN]
    exact Finset.card_sdiff_add_card_inter N U
  have hDifference : N \ (N ∩ U) = F := by
    ext p
    simp only [F, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hSum := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : N ∩ U ⊆ N)
  rw [hDifference] at hSum
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  change (∑ p ∈ S, w p) ≤ smallWeight at hW
  have hBudget : m ≤ offset + (∑ p ∈ F, w p) + ∑ p ∈ N ∩ U, w p := by
    dsimp only [offset]
    omega
  have hInside (j weight : ℕ) (hJ : (N ∩ U).card ≤ j)
      (hPower : 2 ^ j * L ^ (16 - 2 ^ (4 - j)) < 2 ^ (weight + 1)) :
      (∑ p ∈ N ∩ U, w p) ≤ weight := by
    have hProduct : (∏ p ∈ N ∩ U, p) ≤ L ^ (16 - 2 ^ (4 - j)) :=
      (hProducts (N ∩ U) Finset.inter_subset_right).trans (Nat.pow_le_pow_right hL
        (Nat.sub_le_sub_left (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) 16))
    exact small_successor_sum_le hJ
      (fun p hp => (hPrime p (hNG (Finset.mem_inter.mp hp).1)).pos) hProduct hPower
  have hFThree : 3 ≤ F.card := by
    by_contra! hFSmall
    rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with hZero | hOne | hTwo
    · have hInsideW := hInside 4 weightFour (by omega) hWeightFour
      rw [Finset.card_eq_zero.mp hZero, Finset.sum_empty] at hBudget
      omega
    · have hInsideW := hInside 3 weightThree (by omega) hWeightThree
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hOne
      have hrF : r ∈ F := hr.symm ▸ Finset.mem_singleton_self r
      obtain ⟨q, hqG, hAfter, hrDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore (hFN hrF)
      change q ∈ G at hqG
      have hqNotN : q ∉ N := by
        intro hqN
        have hqF := hUp r hrF q hqN (by omega)
        rw [hr, Finset.mem_singleton] at hqF
        omega
      rw [hr, Finset.sum_singleton] at hBudget
      by_cases hqBin : q ∣ 2 ^ m + 1
      · have hrLight : w r ≤ m / 4 + 5 := by
          by_contra! hHeavy
          exact high_weight_nonseed_supplier_not_binary hm4 (hCutLo.trans hm)
            (hPrime r (hNG (hFN hrF))).pos (hPrime q hqG) hrDvd
            (show m / 4 + 6 ≤ w r by omega) hqBin
        omega
      · have hqRaw : q ∣ 1 + 11 ^ e := by
          by_contra hn
          exact hqNotN (Finset.mem_filter.mpr ⟨hqG, hqBin, hn⟩)
        have hqBig := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hqG).2
        have hqY : q ∣ Y := (eleven_normalized_dvd_iff he4 (hPrime q hqG) hqBig).mpr hqRaw
        have hYPos : 0 < Y := Nat.div_pos
          ((by decide : (122 : ℕ) ≤ 1 + 11 ^ 2).trans
            (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) 1)) (by decide)
        have hrPow : (2 : ℕ) ^ w r ≤ Y :=
          ((Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd).trans hAfter).trans (Nat.le_of_dvd hYPos hqY)
        have hrWeight : w r ≤ ell := by
          by_contra! hToo
          exact hY.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hrPow)
        omega
    · have hInsideW := hInside 2 weightTwo (by omega) hWeightTwo
      have hOutsideW := core45_two_nonseed_suffix_weight_le_of_eleven_seed_bound (ell := ell)
        h hS hm4 he4 hb hCore F hFN hTwo hUp hY
      change (∑ p ∈ F, w p) ≤ max (m / 2 + 9) (m / 4 + 5 + ell) at hOutsideW
      rcases le_total (m / 2 + 9) (m / 4 + 5 + ell) with hLe | hLe
      · rw [max_eq_right hLe] at hOutsideW
        omega
      · rw [max_eq_left hLe] at hOutsideW
        omega
  obtain ⟨Z, hZF, hZCard⟩ := Finset.exists_subset_card_eq hFThree
  have hRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hZNotB (p : ℕ) (hp : p ∈ Z) : p ∉ B := fun hpB =>
    (Finset.mem_filter.mp (hFN (hZF hp))).2.1 ((Finset.mem_filter.mp hpB).2.trans hRaw)
  obtain ⟨_, _, hCounts, hBLo, hELo, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 7 at hCounts
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  have hB : B.card ≤ 2 := by omega
  exact (core45_binary_lt_with_nonbinary_outside_prefix (k := 1) h hS hm4 he4 hb hCore
    hG hB hKProd hL hCutLo hBlockCut U hUG hProducts Z (hZF.trans hOut) (by omega) hZNotB).not_ge hm

#print axioms core45_four_nonseed_binary_lt_of_weighted_ranks

end OMA.Erdos1052Z11SevenLargeFourNonseedWeightRank
