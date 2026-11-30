import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11FourLargeReducedGap
import Erdos1052Z11FourLargeJointValuationBound
import Erdos1052Z11TwoAnchorPrimes
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeHighElevenBinaryBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenSupplier (core45_eleven_supplier_at_six_large)
open OMA.Erdos1052Z11SixLargeSmallSupport
  (core45_far_small_support_bounds_at_eighteen core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11FourLargeReducedGap (core45_no_balance_of_large_exterior_tail)
open OMA.Erdos1052Z11FourLargeJointValuationBound (large_exterior_filter_eq_sdiff)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 22000

/-- Two applications of the gap give two additional prefix primes. The large
nonseed and its supplier are excluded from both normalized binary blocks,
whose sizes then force the two other large primes in the tail. -/
private theorem no_high_binary_of_six_large {n b M L₁ L₂ L₃ : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHigh : 10000 ≤ padicValNat 2 n) (heHigh : 838 ≤ n.factorization 11)
    (hL₁₂ : L₁ ≤ L₂) (hL₂₃ : L₂ ≤ L₃)
    (hSupplierSize : L₃ + 1 < (2 : ℕ) ^ (padicValNat 2 n / 3 - 724))
    (hBinarySize : 5 * (M * L₁ * L₂) * L₃ < (2 : ℕ) ^ (2 * (padicValNat 2 n / 4)))
    (hScale₁ : 1022 * (10 ^ 194 * M) < L₁)
    (hScale₂ : 1022 * (10 ^ 194 * (M * L₁)) < L₂)
    (hScale₃ : 1022 * (10 ^ 194 * (M * L₁ * L₂)) < L₃) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → (∏ p ∈ S, p) ≤ M → False := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 18 → G.card ≤ 6 → (∏ p ∈ S, p) ≤ M → False
  intro hCount hG hProduct
  change e % 4 = 2 at he4
  obtain ⟨r, hrG, y, hyG, hrNotBinary, _, hyEleven, hry, hrPower⟩ :=
    core45_eleven_supplier_at_six_large h hS hm4 he4 hb hCore hmHigh heHigh hCount hG
  have hrBig : L₃ < r := Nat.lt_of_succ_lt_succ
    (hSupplierSize.trans_le (Nat.le_of_dvd (Nat.succ_pos r) hrPower))
  have hyBig : L₃ < y := hrBig.trans hry
  have hmPower : L₃ ≤ (2 : ℕ) ^ m :=
    (Nat.le_of_lt ((Nat.lt_succ_self L₃).trans hSupplierSize)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)))
  have hePower : L₃ ≤ (11 : ℕ) ^ e := by
    have hyBound := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ e) hyEleven
    omega
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hTail₀ : (T \ S).card ≤ 6 := hGDef ▸ hG
  obtain ⟨x₁, hx₁, hx₁Small⟩ : ∃ x ∈ T \ S, x < L₁ := by
    by_contra! hFloor
    exact core45_no_balance_of_large_exterior_tail h hS hb hCore (hL₁₂.trans (hL₂₃.trans hmPower))
      (hL₁₂.trans (hL₂₃.trans hePower)) hScale₁ hST (hTail₀.trans (by decide)) hProduct hFloor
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
  have hy122 : 122 < y := (by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  obtain ⟨hJoint, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hJoint
  change X.Coprime Y at hCoprime
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyY : y ∣ Y := by
    have hDvd : y ∣ 122 * Y := by
      dsimp only [Y]
      rwa [Nat.mul_div_cancel' h122]
    exact (hyPrime.dvd_mul.mp hDvd).resolve_left
      (fun hd => hy122.not_ge (Nat.le_of_dvd (by decide) hd))
  have hyNotX : ¬ y ∣ X :=
    hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm
  have hrNotX : ¬ r ∣ X := fun hd =>
    hrNotBinary (hd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  obtain ⟨A, B, hX, hA, hB, _, _⟩ := binary_quotient_two_factor_bounds hm4
    ((by decide : 6 ≤ 10000).trans hmHigh)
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

/-- With six large exteriors and `838 ≤ e`, the binary exponent is less than 28406. -/
theorem core45_m_lt_28406_of_high_eleven_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHigh : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n < 28406 := by
  dsimp only
  intro hCount hG
  by_contra! hm
  have hProduct := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  refine no_high_binary_of_six_large (M := 10 ^ 361) (L₁ := 10 ^ 559) (L₂ := 10 ^ 1118)
    (L₃ := 10 ^ 2236) h hS hm4 he4 hb hCore (by omega) heHigh (by decide +kernel) (by decide +kernel)
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hCount hG hProduct
  · exact (by decide +kernel : (10 : ℕ) ^ 2236 + 1 < 2 ^ 8744).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · exact (by decide +kernel : (5 : ℕ) * (10 ^ 361 * 10 ^ 559 * 10 ^ 1118) * 10 ^ 2236 < 2 ^ 14202).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

/-- With six large exteriors, the smaller far-profile product improves the binary bound. -/
theorem core45_far_m_lt_28086_of_high_eleven_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (heHigh : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n < 28086 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  change T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n < 28086
  intro hCount hG
  by_contra! hm
  obtain ⟨hLarge, _, _, _, hFarProduct⟩ :=
    core45_far_small_support_bounds_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  change 6 ≤ G.card at hLarge
  change (∏ p ∈ S, p) ≤ 10 ^ (220 + 45 * (9 - G.card)) at hFarProduct
  have hProduct : (∏ p ∈ S, p) ≤ 10 ^ 355 :=
    hFarProduct.trans (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by omega))
  refine no_high_binary_of_six_large (M := 10 ^ 355) (L₁ := 10 ^ 553) (L₂ := 10 ^ 1106)
    (L₃ := 10 ^ 2212) h hS hm4 he4 hb hCore (by omega) heHigh (by decide +kernel) (by decide +kernel)
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hCount hG hProduct
  · exact (by decide +kernel : (10 : ℕ) ^ 2212 + 1 < 2 ^ 8638).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · exact (by decide +kernel : (5 : ℕ) * (10 ^ 355 * 10 ^ 553 * 10 ^ 1106) * 10 ^ 2212 < 2 ^ 14042).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

#print axioms core45_m_lt_28406_of_high_eleven_six_large
#print axioms core45_far_m_lt_28086_of_high_eleven_six_large

end OMA.Erdos1052Z11SixLargeHighElevenBinaryBound
