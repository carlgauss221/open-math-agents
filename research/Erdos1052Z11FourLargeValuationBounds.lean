import Erdos1052Z11FourLargeReducedGap
import Erdos1052Z11FourLargeElevenSupplier
import Erdos1052Z11FourLargeBinaryRepresentativeBounds
import Erdos1052Z11NearSmallExteriorProduct
import Erdos1052Z11NearShortElevenSixLarge
import Erdos1052Z11FourLargeAtEighteen

namespace OMA.Erdos1052Z11FourLargeValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FourLargeReducedGap (core45_no_balance_of_four_large_tail)
open OMA.Erdos1052Z11FourLargeElevenSupplier (core45_eleven_supplier_of_four_large)
open OMA.Erdos1052Z11FourLargeBinaryRepresentativeBounds (core45_four_large_binary_representatives_gt)
open OMA.Erdos1052Z11NearSmallExteriorProduct (core45_near_small_exterior_product_le)
open OMA.Erdos1052Z11NearShortElevenSixLarge (core45_near_six_large_short_eleven)
open OMA.Erdos1052Z11FourLargeAtEighteen (core45_four_large_at_eighteen)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 12000
set_option exponentiation.threshold 13000

private theorem no_high_m_of_four_large {n b M L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11)
    (hBinarySize : 5 * M * L < (2 : ℕ) ^ (2 * (padicValNat 2 n / 4)))
    (hNonseedSize : L + 1 < (2 : ℕ) ^ (padicValNat 2 n - 2468))
    (hScale : 1022 * (10 ^ 194 * M) < L) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 4 → (∏ p ∈ S, p) ≤ M → False := by
  dsimp only
  intro hCount hGCount hProduct
  obtain ⟨r, _, u, _, v, _, y, _, hG, hDistinct, _, hrNoBinary, _, _, _, hyEleven,
    _, _, _, _, _, hWeight, hry, _⟩ :=
    core45_eleven_supplier_of_four_large h hS hm4 he4 hb hCore heLarge hCount hGCount
  have hrBig : L < r := by
    have hPowDvd : (2 : ℕ) ^ (padicValNat 2 n - 2468) ∣ r + 1 := by
      exact (pow_dvd_pow 2 (by omega : padicValNat 2 n - 2468 ≤ padicValNat 2 (r + 1))).trans
        pow_padicValNat_dvd
    have hSize := Nat.le_of_dvd (Nat.succ_pos r) hPowDvd
    omega
  obtain ⟨huBig, hvBig⟩ := core45_four_large_binary_representatives_gt
    h hS hm4 he4 hb hCore hG hDistinct hrNoBinary hyEleven hProduct hBinarySize
  have hyBig : L < y := hrBig.trans hry
  have hm : L ≤ (2 : ℕ) ^ padicValNat 2 n :=
    (Nat.le_of_lt (lt_trans (Nat.lt_succ_self L) hNonseedSize)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _))
  have he : L ≤ (11 : ℕ) ^ n.factorization 11 := by
    have hyBound := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ n.factorization 11) hyEleven
    omega
  refine core45_no_balance_of_four_large_tail h hS hb hCore hm he hScale hGCount hProduct ?_
  intro p hp
  rw [hG] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hrBig.le
  · exact huBig.le
  · exact hvBig.le
  · exact hyBig.le

private theorem small_product_of_four_large {T : Finset ℕ}
    (hCount : T.card ≤ 18) (hLarge : 4 ≤ (T.filter fun p => 10 ^ 45 < p).card) :
    (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 630 := by
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hS : S = T \ G := by
    ext p
    simp only [S, G, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hSmall⟩
      exact ⟨hp, fun hLarge => hLarge.2.not_ge hSmall⟩
    · rintro ⟨hp, hNot⟩
      exact ⟨hp, le_of_not_gt fun hLarge => hNot ⟨hp, hLarge⟩⟩
  have hCard : S.card ≤ 14 := by
    rw [hS, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change 4 ≤ G.card at hLarge
    change T.card - G.card ≤ 14
    omega
  calc
    (∏ p ∈ S, p) ≤ ∏ _p ∈ S, (10 : ℕ) ^ 45 := Finset.prod_le_prod
      (fun _ _ => Nat.zero_le _) (fun p hp => (Finset.mem_filter.mp hp).2)
    _ = ((10 : ℕ) ^ 45) ^ S.card := Finset.prod_const _
    _ ≤ ((10 : ℕ) ^ 45) ^ 14 := Nat.pow_le_pow_right (by decide) hCard
    _ = 10 ^ 630 := by rw [← pow_mul]

private theorem four_large_count_min {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 4 ≤ (T.filter fun p => 10 ^ 45 < p).card := by
  dsimp only
  intro hCount
  obtain ⟨H, hH, hCard, hBig⟩ := core45_four_large_at_eighteen h hS hm4 he4 hb hCore hCount
  rw [← hCard]
  exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr
    ⟨hH hp, (by decide : (10 : ℕ) ^ 45 ≤ 5 * 10 ^ 45).trans_lt (hBig p hp)⟩

/-- At a high exponent of eleven, four large exteriors force a uniform bound
on the binary valuation in the eighteen-exterior window. -/
theorem core45_m_lt_9700_of_four_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 4 → padicValNat 2 n < 9700 := by
  dsimp only
  intro hCount hGCount
  by_contra! hm
  have hLarge := four_large_count_min h hS hm4 he4 hb hCore hCount
  apply no_high_m_of_four_large (M := 10 ^ 630) (L := 10 ^ 828)
    h hS hm4 he4 hb hCore heLarge _ _ _ hCount hGCount
    (small_product_of_four_large hCount hLarge)
  · exact (by decide +kernel : 5 * 10 ^ 630 * 10 ^ 828 < (2 : ℕ) ^ 4850).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · exact (by decide +kernel : 10 ^ 828 + 1 < (2 : ℕ) ^ 5538).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · decide +kernel

/-- With a close prime, four large exteriors leave a high eleven exponent
and a prime binary half-index below 4003. -/
theorem core45_near_m_lt_8006_of_four_large {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 4 →
    838 ≤ n.factorization 11 ∧ padicValNat 2 n < 8006 ∧ (padicValNat 2 n / 2).Prime := by
  dsimp only
  intro hCount hGCount
  have heLarge : 838 ≤ n.factorization 11 := by
    by_contra! heSmall
    obtain ⟨_, _, heCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
    have heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386 := by omega
    obtain ⟨H, hH, hCard, hBig⟩ := core45_near_six_large_short_eleven
      h hS hm4 he4 hb hCore hc hcD heShort hCount
    have hSubset : H ⊆ _ := fun p hp => Finset.mem_filter.mpr
      ⟨hH hp, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hBig p hp)⟩
    have hCompare := (Finset.card_le_card hSubset).trans hGCount
    omega
  have hmHi : padicValNat 2 n < 8006 := by
    by_contra! hm
    have hLarge := four_large_count_min h hS hm4 he4 hb hCore hCount
    apply no_high_m_of_four_large (M := 10 ^ 503) (L := 10 ^ 701)
      h hS hm4 he4 hb hCore heLarge _ _ _ hCount hGCount
      (core45_near_small_exterior_product_le h hS hm4 he4 hb hCore hc hcD hCount hLarge)
    · exact (by decide +kernel : 5 * 10 ^ 503 * 10 ^ 701 < (2 : ℕ) ^ 4002).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    · exact (by decide +kernel : 10 ^ 701 + 1 < (2 : ℕ) ^ 5538).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    · decide +kernel
  refine ⟨heLarge, hmHi, ?_⟩
  exact (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).2.resolve_right
    (by omega)

#print axioms core45_m_lt_9700_of_four_large
#print axioms core45_near_m_lt_8006_of_four_large

end OMA.Erdos1052Z11FourLargeValuationBounds
