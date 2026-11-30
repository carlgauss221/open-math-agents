import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FourLargeReducedGap
import Erdos1052Z11TwoAnchorPrimes
import Erdos1052Z11NearSmallExteriorProduct
import Erdos1052Z11FourLargeJointValuationBound
import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeBinaryValuationBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_eleven_supplier_of_five_large)
open OMA.Erdos1052Z11FourLargeReducedGap (core45_no_balance_of_large_exterior_tail)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open OMA.Erdos1052Z11NearSmallExteriorProduct (core45_near_small_exterior_product_le_of_five_large)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11FourLargeJointValuationBound (large_exterior_filter_eq_sdiff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 22000

private theorem no_high_binary_of_five_large {n b M L₁ L₂ : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11)
    (hL : 0 < L₁) (hLOrder : L₁ ≤ L₂)
    (hRSize : L₂ + 1 < (2 : ℕ) ^ (padicValNat 2 n / 2 - 1160))
    (hBinarySize : 5 * M * L₁ * L₂ < (2 : ℕ) ^ (2 * (padicValNat 2 n / 4)))
    (hScale₁ : 1022 * (10 ^ 194 * M) < L₁)
    (hScale₂ : 1022 * (10 ^ 194 * (M * L₁)) < L₂) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M → False := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  change e % 4 = 2 at he4
  change T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M → False
  intro hCount hGCount hProduct
  obtain ⟨r, hrG, y, hyG, hrBinary, _, hyEleven, hry, hrDvd, _⟩ :=
    core45_eleven_supplier_of_five_large h hS hm4 he4 hb hCore heLarge hCount hGCount
  change r ∈ G at hrG
  change y ∈ G at hyG
  have hrBig : L₂ < r := by
    have hSize := Nat.le_of_dvd (Nat.succ_pos r) hrDvd
    omega
  have hyBig : L₂ < y := by omega
  have hm₂ : L₂ ≤ (2 : ℕ) ^ m :=
    (Nat.le_of_lt (lt_trans (Nat.lt_succ_self L₂) hRSize)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp only [m]; omega))
  have he₂ : L₂ ≤ (11 : ℕ) ^ e := by
    have hyBound := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ e) hyEleven
    omega
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  have hTailCount : (T \ S).card ≤ 5 := hGDef ▸ hGCount
  have hST : S ⊆ T := Finset.filter_subset _ _
  obtain ⟨x, hx, hxSmall⟩ : ∃ x ∈ T \ S, x < L₁ := by
    by_contra! hFloor
    exact core45_no_balance_of_large_exterior_tail h hS hb hCore (hLOrder.trans hm₂)
      (hLOrder.trans he₂) hScale₁ hST (hTailCount.trans (by decide)) hProduct hFloor
  let U := insert x S
  let R : Finset ℕ := {r, y}
  have hUT : U ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hST
  have hRSize : R.card = 2 := Finset.card_pair (by omega : r ≠ y)
  have hRBig (p : ℕ) (hp : p ∈ R) : L₂ < p := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hrBig
    · exact hyBig
  have hRIn : R ⊆ T \ U := by
    intro p hpR
    have hpG : p ∈ G := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hpR
      rcases hpR with rfl | rfl
      · exact hrG
      · exact hyG
    obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp (hGDef ▸ hpG)
    refine Finset.mem_sdiff.mpr ⟨hpT, fun hpU => ?_⟩
    obtain hpX | hpS' := Finset.mem_insert.mp hpU
    · exact (hxSmall.trans_le hLOrder).not_ge (hpX ▸ (hRBig p hpR).le)
    · exact hpS hpS'
  have hUTail : (T \ U).card ≤ 4 := by
    have hEq : T \ U = (T \ S).erase x := by
      ext p
      simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hEq, Finset.card_erase_of_mem hx]
    exact Nat.sub_le_sub_right hTailCount 1
  have hRest : ((T \ U) \ R).card ≤ 1 + 1 := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hRIn
    omega
  have hUProd : (∏ p ∈ U, p) ≤ M * L₁ := by
    change (∏ p ∈ insert x S, p) ≤ M * L₁
    rw [Finset.prod_insert (Finset.mem_sdiff.mp hx).2, Nat.mul_comm M L₁]
    exact Nat.mul_le_mul hxSmall.le hProduct
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hyPrime : y.Prime := hPrime y (Finset.mem_filter.mp hyG).1
  have hy122 : 122 < y := (by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  obtain ⟨hJoint, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hJoint
  change X.Coprime Y at hCoprime
  have h122 : 122 ∣ 1 + 11 ^ e := calc
    (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
      Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
    _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hyY : y ∣ Y := by
    have hDvd : y ∣ 122 * Y := by
      dsimp only [Y]
      rwa [Nat.mul_div_cancel' h122]
    exact (hyPrime.dvd_mul.mp hDvd).resolve_left
      (fun hD => hy122.not_ge (Nat.le_of_dvd (by decide) hD))
  have hyNoX : ¬ y ∣ X :=
    hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm
  have hrNoX : ¬ r ∣ X := fun hD => hrBinary (hD.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨A, B, hX, hA, hB, _, _⟩ := binary_quotient_two_factor_bounds hm4
    ((by decide : 6 ≤ 5006).trans hmLo)
  change X = A * B at hX
  have hAB : A * B ∣ ∏ p ∈ T, p := by
    rw [← hX]
    exact (dvd_mul_right X Y).trans hJoint
  have hNoR (p : ℕ) (hp : p ∈ R) : ¬ p ∣ A * B := by
    rw [← hX]
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hrNoX
    · exact hyNoX
  have hBlock {C : ℕ} (hC : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * C) : (M * L₁) * L₂ ^ 1 < C := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    simpa only [pow_one, Nat.mul_assoc] using hBinarySize.trans_le hC
  obtain ⟨H, hH, hHCard, hHBig⟩ := two_anchor_primes hPrime hUT hAB hNoR hRest hUProd
    (hL.trans_le hLOrder) (hBlock hA) (hBlock hB)
  have hCover : H = (T \ U) \ R :=
    Finset.eq_of_subset_of_card_le hH (hRest.trans hHCard.ge)
  have hFloor₂ (p : ℕ) (hp : p ∈ T \ U) : L₂ ≤ p := by
    by_cases hpR : p ∈ R
    · exact (hRBig p hpR).le
    · have hpH : p ∈ H := by
        rw [hCover]
        exact Finset.mem_sdiff.mpr ⟨hp, hpR⟩
      exact (hHBig p hpH).le
  exact core45_no_balance_of_large_exterior_tail h hS hb hCore hm₂ he₂ hScale₂ hUT
    (hUTail.trans (by decide)) hUProd hFloor₂

private theorem small_product_of_five_large {T : Finset ℕ} (hCount : T.card ≤ 18)
    (hLarge : 5 ≤ (T.filter fun p => 10 ^ 45 < p).card) :
    (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 585 := by
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSplit := Finset.card_sdiff_add_card_eq_card hST
  change 5 ≤ G.card at hLarge
  rw [← hGDef] at hSplit
  have hSCard : S.card ≤ 13 := by omega
  calc
    (∏ p ∈ S, p) ≤ ∏ _p ∈ S, (10 : ℕ) ^ 45 := Finset.prod_le_prod
      (fun _ _ => Nat.zero_le _) (fun p hp => (Finset.mem_filter.mp hp).2)
    _ = ((10 : ℕ) ^ 45) ^ S.card := Finset.prod_const _
    _ ≤ ((10 : ℕ) ^ 45) ^ 13 := Nat.pow_le_pow_right (by decide) hSCard
    _ = 10 ^ 585 := by rw [← pow_mul]

/-- Five large exteriors at the high eleven exponents bound the binary valuation. -/
theorem core45_m_lt_19502_of_five_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → padicValNat 2 n < 19502 := by
  dsimp only
  intro hCount hGCount
  by_contra! hm
  have hLarge := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  apply no_high_binary_of_five_large (M := 10 ^ 585) (L₁ := 10 ^ 783) (L₂ := 10 ^ 1566)
    h hS hm4 he4 hb hCore heLarge (by decide +kernel) (by decide +kernel) _ _
    (by decide +kernel) (by decide +kernel) hCount hGCount
    (small_product_of_five_large hCount hLarge)
  · exact (by decide +kernel : 10 ^ 1566 + 1 < (2 : ℕ) ^ 8591).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · exact (by decide +kernel : 5 * 10 ^ 585 * 10 ^ 783 * 10 ^ 1566 < (2 : ℕ) ^ 9750).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

/-- The six short exterior primes of a close profile improve the binary bound. -/
theorem core45_near_m_lt_16126_of_five_large {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → padicValNat 2 n < 16126 := by
  dsimp only
  intro hCount hGCount
  by_contra! hm
  have hLarge := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  apply no_high_binary_of_five_large (M := 10 ^ 458) (L₁ := 10 ^ 656) (L₂ := 10 ^ 1312)
    h hS hm4 he4 hb hCore heLarge (by decide +kernel) (by decide +kernel) _ _
    (by decide +kernel) (by decide +kernel) hCount hGCount
    (core45_near_small_exterior_product_le_of_five_large h hS hm4 he4 hb hCore hc hcD hCount hLarge)
  · exact (by decide +kernel : 10 ^ 1312 + 1 < (2 : ℕ) ^ 6903).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · exact (by decide +kernel : 5 * 10 ^ 458 * 10 ^ 656 * 10 ^ 1312 < (2 : ℕ) ^ 8062).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

#print axioms core45_m_lt_19502_of_five_large
#print axioms core45_near_m_lt_16126_of_five_large

end OMA.Erdos1052Z11FiveLargeBinaryValuationBound
