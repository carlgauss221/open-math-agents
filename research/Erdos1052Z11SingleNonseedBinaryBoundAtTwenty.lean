import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11FourLargeReducedGap
import Erdos1052Z11FourLargeJointValuationBound
import Erdos1052Z11TwoAnchorPrimes
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11SixLargeAtTwentyExponents
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11SmallBinaryWeight989AtTwenty
import Erdos1052Z11SingleNonseedBinaryGapConstantsAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedBinaryBoundAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FourLargeReducedGap (core45_no_balance_of_large_exterior_tail)
open OMA.Erdos1052Z11FourLargeJointValuationBound (large_exterior_filter_eq_sdiff)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents
  (core45_far_six_large_at_twenty_small_product core45_near_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SmallBinaryWeight989AtTwenty (core45_six_large_small_weight_le_989_at_twenty)
open OMA.Erdos1052Z11SingleNonseedBinaryGapConstantsAtTwenty
  (binaryGapScaleAtTwenty single_nonseed_binary_gap_constants_far single_nonseed_binary_gap_constants_near)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 40000

/-- The unique large nonseed and its eleven supplier leave two large binary
anchors after the first two abundance gaps add smaller primes to the prefix. -/
private theorem no_high_binary_with_single_nonseed {n b M L₁ L₂ L₃ : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHigh : 6 ≤ padicValNat 2 n)
    (hL₁₂ : L₁ ≤ L₂) (hL₂₃ : L₂ ≤ L₃)
    (hSupplierSize : L₃ + 1 < (2 : ℕ) ^ (padicValNat 2 n - 1373))
    (hBinarySize : 5 * (M * L₁ * L₂) * L₃ < (2 : ℕ) ^ (2 * (padicValNat 2 n / 4)))
    (hScale₁ : 1022 * (10 ^ 194 * M) < L₁)
    (hScale₂ : 1022 * (10 ^ 194 * (M * L₁)) < L₂)
    (hScale₃ : 1022 * (10 ^ 194 * (M * L₁ * L₂)) < L₃) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → (∏ p ∈ S, p) ≤ M → False := by
  intro P T S G m e N hCount hG hN hProduct
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  obtain ⟨r, hrN, y, hy, hOrder, _, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hN
  have hry := Nat.lt_of_succ_le hOrder
  change r ∈ N at hrN
  obtain ⟨hrG, hrNotBinary, _⟩ := Finset.mem_filter.mp hrN
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  change y ∣ Y at hyY
  have hrOnly : N = {r} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hN
    rw [hu] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  have hW : W ≤ 989 :=
    (core45_six_large_small_weight_le_989_at_twenty h hS hm4 he4 hb hCore hCount hG).1
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hVal
  rw [hG, hN, hrOnly, Finset.sum_singleton] at hVal
  have hrWeight : m - 1373 ≤ padicValNat 2 (r + 1) := by omega
  have hrPower : (2 : ℕ) ^ (m - 1373) ∣ r + 1 :=
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd
  have hrBig : L₃ < r := Nat.lt_of_succ_lt_succ
    (hSupplierSize.trans_le (Nat.le_of_dvd (Nat.succ_pos r) hrPower))
  have hyBig : L₃ < y := hrBig.trans hry
  have hmPower : L₃ ≤ (2 : ℕ) ^ m :=
    (Nat.le_of_lt ((Nat.lt_succ_self L₃).trans hSupplierSize)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _))
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hePower : L₃ ≤ (11 : ℕ) ^ e := by
    have hyBound := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ e)
      (hyY.trans (Nat.div_dvd_of_dvd h122))
    omega
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hTail₀ : (T \ S).card ≤ 6 := hGDef ▸ hG.le
  obtain ⟨x₁, hx₁, hx₁Small⟩ : ∃ x ∈ T \ S, x < L₁ := by
    by_contra! hFloor
    exact core45_no_balance_of_large_exterior_tail h hS hb hCore
      (hL₁₂.trans (hL₂₃.trans hmPower)) (hL₁₂.trans (hL₂₃.trans hePower))
      hScale₁ hST (hTail₀.trans (by decide)) hProduct hFloor
  let S₁ := insert x₁ S
  have hS₁T : S₁ ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hx₁).1 hST
  have hTail₁ : (T \ S₁).card ≤ 5 := by
    change (T \ insert x₁ S).card ≤ 5
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx₁]
    exact Nat.sub_le_sub_right hTail₀ 1
  have hS₁Product : (∏ p ∈ S₁, p) ≤ M * L₁ := by
    change (∏ p ∈ insert x₁ S, p) ≤ _
    rw [Finset.prod_insert (Finset.mem_sdiff.mp hx₁).2, Nat.mul_comm M L₁]
    exact Nat.mul_le_mul hx₁Small.le hProduct
  obtain ⟨x₂, hx₂, hx₂Small⟩ : ∃ x ∈ T \ S₁, x < L₂ := by
    by_contra! hFloor
    exact core45_no_balance_of_large_exterior_tail h hS hb hCore (hL₂₃.trans hmPower)
      (hL₂₃.trans hePower) hScale₂ hS₁T (hTail₁.trans (by decide)) hS₁Product hFloor
  let U := insert x₂ S₁
  have hUT : U ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hx₂).1 hS₁T
  have hTail₂ : (T \ U).card ≤ 4 := by
    change (T \ insert x₂ S₁).card ≤ 4
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx₂]
    exact Nat.sub_le_sub_right hTail₁ 1
  have hUProduct : (∏ p ∈ U, p) ≤ M * L₁ * L₂ := by
    change (∏ p ∈ insert x₂ S₁, p) ≤ _
    rw [Finset.prod_insert (Finset.mem_sdiff.mp hx₂).2, Nat.mul_comm (M * L₁) L₂]
    exact Nat.mul_le_mul hx₂Small.le hS₁Product
  let R : Finset ℕ := {r, y}
  have hRCard : R.card = 2 := Finset.card_pair hry.ne
  have hRData (p : ℕ) (hp : p ∈ R) : p ∈ G ∧ L₃ < p := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨hrG, hrBig⟩
    · exact ⟨hyG, hyBig⟩
  have hRSub : R ⊆ T \ U := by
    intro p hp
    obtain ⟨hpG, hpBig⟩ := hRData p hp
    obtain ⟨hpT, hpNotS⟩ := Finset.mem_sdiff.mp (hGDef ▸ hpG)
    refine Finset.mem_sdiff.mpr ⟨hpT, ?_⟩
    change p ∉ insert x₂ (insert x₁ S)
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun hpEq => (hx₂Small.trans_le hL₂₃).not_ge (hpEq ▸ hpBig.le),
      fun hpEq => (hx₁Small.trans_le (hL₁₂.trans hL₂₃)).not_ge (hpEq ▸ hpBig.le), hpNotS⟩
  have hRemaining : ((T \ U) \ R).card ≤ 1 + 1 := by
    have hPartition := Finset.card_sdiff_add_card_eq_card hRSub
    omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hyPrime : y.Prime := hPrime y (Finset.mem_filter.mp hyG).1
  obtain ⟨hJoint, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hJoint
  change X.Coprime Y at hCoprime
  have hyNotX : ¬ y ∣ X :=
    hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm
  have hrNotX : ¬ r ∣ X := fun hd =>
    hrNotBinary (hd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  obtain ⟨A, B, hX, hA, hB, _, _⟩ := binary_quotient_two_factor_bounds hm4 hmHigh
  change X = A * B at hX
  have hAB : A * B ∣ ∏ p ∈ T, p := hX ▸ (dvd_mul_right X Y).trans hJoint
  have hNoR (p : ℕ) (hp : p ∈ R) : ¬ p ∣ A * B := by
    rw [← hX]
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hrNotX
    · exact hyNotX
  have hBlock {B₀ : ℕ} (hB₀ : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * B₀) :
      (M * L₁ * L₂) * L₃ ^ 1 < B₀ := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    simpa only [pow_one, Nat.mul_assoc] using hBinarySize.trans_le hB₀
  obtain ⟨H, hH, hHCard, hHBig⟩ := two_anchor_primes (K := 1) hPrime hUT hAB hNoR
    hRemaining hUProduct ((Nat.zero_le _).trans_lt hScale₃) (hBlock hA) (hBlock hB)
  have hCover : H = (T \ U) \ R := Finset.eq_of_subset_of_card_le hH (hRemaining.trans hHCard.ge)
  have hFloor₃ (p : ℕ) (hp : p ∈ T \ U) : L₃ ≤ p := by
    by_cases hpR : p ∈ R
    · exact (hRData p hpR).2.le
    · exact (hHBig p (hCover.symm ▸ Finset.mem_sdiff.mpr ⟨hp, hpR⟩)).le
  exact core45_no_balance_of_large_exterior_tail h hS hb hCore hmPower hePower hScale₃ hUT
    (hTail₂.trans (by decide)) hUProduct hFloor₃

private theorem single_nonseed_binary_lt_of_small_product {n b M cut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hCut : 6 ≤ cut)
    (hSupplier : binaryGapScaleAtTwenty M ^ 4 + 1 < 2 ^ (cut - 1373))
    (hBinary : 5 * (M * binaryGapScaleAtTwenty M * binaryGapScaleAtTwenty M ^ 2) *
        binaryGapScaleAtTwenty M ^ 4 < 2 ^ (2 * (cut / 4))) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → (∏ p ∈ S, p) ≤ M → m < cut := by
  intro P T S G m e N hCount hG hN hProduct
  by_contra! hHigh
  let L := binaryGapScaleAtTwenty M
  have hScale : 1022 * (10 ^ 194 * M) < L := Nat.lt_succ_self _
  have hLPos : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hScale₂ : 1022 * (10 ^ 194 * (M * L)) < L ^ 2 := by
    calc
      _ = (1022 * (10 ^ 194 * M)) * L := by ac_rfl
      _ < L * L := Nat.mul_lt_mul_of_pos_right hScale hLPos
      _ = L ^ 2 := (pow_two _).symm
  have hScale₃ : 1022 * (10 ^ 194 * (M * L * L ^ 2)) < L ^ 4 := by
    calc
      _ = (1022 * (10 ^ 194 * M)) * (L * L ^ 2) := by ac_rfl
      _ < L * (L * L ^ 2) := Nat.mul_lt_mul_of_pos_right hScale (by positivity)
      _ = L ^ 4 := by rw [← pow_succ', ← pow_succ']
  have hSupplierSize := hSupplier.trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hHigh 1373))
  have hBinarySize := hBinary.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
    (Nat.mul_le_mul_left 2 (Nat.div_le_div_right hHigh)))
  refine no_high_binary_with_single_nonseed h hS hm4 he4 hb hCore (hCut.trans hHigh)
    (L₁ := L) (L₂ := L ^ 2) (L₃ := L ^ 4) ?_ ?_
    hSupplierSize hBinarySize hScale hScale₂ hScale₃ hCount hG hN hProduct
  · simpa only [pow_one] using Nat.pow_le_pow_right hLPos (by decide : 1 ≤ 2)
  · exact Nat.pow_le_pow_right hLPos (by decide : 2 ≤ 4)

/-- With twenty exteriors, six large and one large nonseed, the binary
valuation is less than 35906, or 32822 in the distant profiles. -/
theorem core45_single_nonseed_binary_bounds_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      m < 35906 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → m < 32822) := by
  intro P T G m e N hCount hG hN
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : m < 32822 := by
    have hProduct :=
      (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
    exact single_nonseed_binary_lt_of_small_product (M := 10 ^ 445) (cut := 32822)
      h hS hm4 he4 hb hCore (by decide) single_nonseed_binary_gap_constants_far.1
      single_nonseed_binary_gap_constants_far.2 hCount hG hN hProduct
  refine ⟨?_, hFar⟩
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    have hProduct :=
      (core45_near_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG).2
    exact single_nonseed_binary_lt_of_small_product (M := 10 ^ 503) (cut := 35906)
      h hS hm4 he4 hb hCore (by decide) single_nonseed_binary_gap_constants_near.1
      single_nonseed_binary_gap_constants_near.2 hCount hG hN hProduct
  · exact (hFar (fun c hc hcD => hNear ⟨c, hc, hcD⟩)).trans (by decide)

#print axioms core45_single_nonseed_binary_bounds_at_twenty

end OMA.Erdos1052Z11SingleNonseedBinaryBoundAtTwenty
