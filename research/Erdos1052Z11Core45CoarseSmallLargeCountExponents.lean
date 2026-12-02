import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45CoarseSmallLargeCountExponents

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel
  (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap
  (exists_mixed_denominator_prefix_of_scale_of_card)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 600000

private theorem small_exterior_product_le {T : Finset ℕ} {c : ℕ} :
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    S.card ≤ c → (∏ p ∈ S, p) ≤ 10 ^ (45 * c) := by
  intro S hCount
  calc
    _ ≤ ∏ _p ∈ S, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ = 10 ^ (45 * S.card) := by rw [Finset.prod_const, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 45 hCount)

private theorem seed_powers_lt_of_denominator_count {n b M L d : ℕ}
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
    G.card + 2 ≤ d → (∏ p ∈ S, p) ≤ M → 2 * (2 ^ d - 1) * (10 ^ 194 * M) < L →
      (2 : ℕ) ^ m < L ^ (2 ^ (d - 1)) ∧ (11 : ℕ) ^ e < L ^ (2 ^ (d - 1)) := by
  intro P T S G m e hCount hSProd hScale
  let R := ∏ p ∈ coreWith2179742219647188991 b ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  obtain ⟨hDCard, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hDCard
  change R.den ≤ 10 ^ 194 * M at hDen
  have hCard : D.card ≤ d := hDCard ▸ hCount
  have hLocalScale : 2 * (2 ^ d - 1) * R.den < L :=
    (Nat.mul_le_mul_left _ hDen).trans_lt hScale
  obtain ⟨U, hUD, hUCard, hSmall, _⟩ :=
    exists_mixed_denominator_prefix_of_scale_of_card (k := D.card)
      hCard le_rfl hPos hR hLocalScale hBalance
  have hU : U = D := Finset.eq_of_subset_of_card_le hUD hUCard.ge
  rw [hU] at hSmall
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hFloor : L ^ (2 ^ (D.card - 1)) ≤ L ^ (2 ^ (d - 1)) :=
    Nat.pow_le_pow_right hL
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hCard 1))
  exact ⟨(hSmall _ (Finset.mem_insert_self _ _)).trans_le hFloor,
    (hSmall _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans_le hFloor⟩

/-- The binary exponent is bounded when there are at most six large
exteriors among at most twenty exteriors. -/
theorem core45_binary_le_of_at_most_six_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card ≤ 6 → padicValNat 2 n ≤ 352000 := by
  intro P T G hCount hG6
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hBinary : (2 : ℕ) ^ padicValNat 2 n < 2 ^ 352001 := by
    by_cases hG5 : G.card ≤ 5
    · have hCard : G.card + 2 ≤ 7 := by omega
      have hSmall : S.card ≤ 20 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans hCount
      have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 900 := small_exterior_product_le (T := T) hSmall
      obtain ⟨hPower, _⟩ := seed_powers_lt_of_denominator_count
        (d := 7) (M := 10 ^ 900) (L := 255 * 10 ^ 1094)
        h hS hm4 he4 hb hCore hCard hSProd (by decide +kernel)
      exact hPower.trans (by decide +kernel)
    · have hPart : S.card + G.card = T.card := by
        simpa only [S, G, not_le] using
          Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
      have hCard : G.card + 2 ≤ 8 := by omega
      have hSmall : S.card ≤ 14 := by omega
      have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 630 := small_exterior_product_le (T := T) hSmall
      obtain ⟨hPower, _⟩ := seed_powers_lt_of_denominator_count
        (d := 8) (M := 10 ^ 630) (L := 511 * 10 ^ 824)
        h hS hm4 he4 hb hCore hCard hSProd (by decide +kernel)
      exact hPower.trans (by decide +kernel)
  by_contra! hm
  exact hBinary.not_ge (Nat.pow_le_pow_right Nat.zero_lt_two hm)

/-- The eleven exponent is bounded when there are at most eight large
exteriors among at most twenty exteriors. -/
theorem core45_eleven_le_of_at_most_eight_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card ≤ 8 → n.factorization 11 ≤ 550000 := by
  intro P T G hCount hG8
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hCard : G.card + 2 ≤ 10 := by omega
  have hSmall : S.card ≤ 20 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hCount
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 900 := small_exterior_product_le (T := T) hSmall
  obtain ⟨_, hPower⟩ := seed_powers_lt_of_denominator_count
    (d := 10) (M := 10 ^ 900) (L := 2047 * 10 ^ 1094)
    h hS hm4 he4 hb hCore hCard hSProd (by decide +kernel)
  have hEleven : (11 : ℕ) ^ n.factorization 11 < 11 ^ 550001 :=
    hPower.trans (by decide +kernel)
  by_contra! he
  exact hEleven.not_ge (Nat.pow_le_pow_right (by decide) he)

#print axioms core45_binary_le_of_at_most_six_large_at_twenty
#print axioms core45_eleven_le_of_at_most_eight_large_at_twenty

end OMA.Erdos1052Z11Core45CoarseSmallLargeCountExponents
