import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11MixedDenominatorFourFactorProduct
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11SevenLargeElevenPowerBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorFourFactorProduct (mixed_denominator_factor_product_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 14000
set_option maxHeartbeats 5500000

/-- The support of the normalized eleven seed and the ranks of its large
factors bound the eleven power. -/
theorem core45_seven_large_eleven_power_bound_of_small_support {n b M L seedBound : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := (11 : ℕ) ^ n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + Q) / 122)
    G.card = 7 → (∏ p ∈ S, p) ≤ M →
    (∏ p ∈ S.filter (fun p => p ∣ (1 + Q) / 122), p) ≤ seedBound →
    1022 * (10 ^ 194 * M) < L → Q ≤ 122 * seedBound * L ^ (2 ^ 8 - 2 ^ (8 - E.card)) := by
  intro P T S G Q E hG hSProd hSmallY hScale
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + Q) / 122
  let S₁ := S.filter (fun p => p ∣ Y)
  let D := insert (2 ^ m) (insert Q G)
  change e % 4 = 2 at he4
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  change (∏ p ∈ S₁, p) ≤ seedBound at hSmallY
  have hSeedBound : 0 < seedBound := (Finset.prod_pos (fun p hp =>
    (hPrime p (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).pos)).trans_le hSmallY
  have h122 : 122 ∣ 1 + Q := by
    change 122 ∣ 1 + 11 ^ e
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYProd := prime_divisor_filter_product_eq hPrime hYDvd
  have hSupports : S₁ ∪ E = T.filter (fun p => p ∣ Y) := by
    ext p
    simp only [S₁, E, S, G, Y, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hDis : Disjoint S₁ E := Finset.disjoint_left.mpr fun p hpS hpE =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
  rw [← hSupports, Finset.prod_union hDis] at hYProd
  have hSupport : Q ≤ 122 * seedBound * (∏ p ∈ E, p) := calc
    Q ≤ 1 + Q := Nat.le_add_left _ _
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = 122 * (∏ p ∈ S₁, p) * (∏ p ∈ E, p) := by rw [← hYProd, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSmallY)
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  by_cases hQ : L ^ 128 ≤ Q
  · have hQMem : Q ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hQNot : Q ∉ G := by
      intro hQG
      have hP := hPrime Q (Finset.mem_of_mem_filter _ hQG)
      change Nat.Prime (11 ^ e) at hP
      have hExp := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) hP).mp rfl).2
      omega
    have hESub : E ⊆ D.erase Q := by
      intro p hp
      have hpG := (Finset.mem_filter.mp hp).1
      exact Finset.mem_erase.mpr
        ⟨fun hEq => hQNot (hEq ▸ hpG), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpG)⟩
    obtain ⟨hDCard, hDPos, hR, hDen, hBalance⟩ :=
      core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
    change D.card = G.card + 2 at hDCard
    have hNine : D.card = 9 := by omega
    have hProd := mixed_denominator_factor_product_le hNine hQMem hQ hESub
      hDPos hR ((Nat.mul_le_mul_left 1022 hDen).trans_lt hScale) hBalance
    exact hSupport.trans (Nat.mul_le_mul_left _ hProd)
  · rcases Nat.eq_zero_or_pos E.card with hEmpty | hPositive
    · simpa [Finset.card_eq_zero.mp hEmpty] using hSupport
    · have hSmallPow : (2 : ℕ) ^ (8 - E.card) ≤ 2 ^ 7 :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hExponent : 128 ≤ (2 : ℕ) ^ 8 - 2 ^ (8 - E.card) := by omega
      exact (lt_of_not_ge hQ).le.trans
        ((Nat.pow_le_pow_right hL hExponent).trans
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hSeedBound)))

theorem core45_seven_large_eleven_power_bound_of_card {n b M L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := (11 : ℕ) ^ n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + Q) / 122)
    G.card = 7 → (∏ p ∈ S, p) ≤ M → 1022 * (10 ^ 194 * M) < L →
      Q ≤ 122 * M * L ^ (2 ^ 8 - 2 ^ (8 - E.card)) := by
  intro P T S G Q E hG hSProd hScale
  have hSPos (p : ℕ) (hp : p ∈ S) : 1 ≤ p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1)) : Nat.Prime p).pos
  have hSmallY : (∏ p ∈ S.filter (fun p => p ∣ (1 + Q) / 122), p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => hSPos p hp)).trans hSProd
  exact core45_seven_large_eleven_power_bound_of_small_support h hS hm4 he4 hb hCore
    hG hSProd hSmallY hScale

/-- With seven large exteriors and at most four large factors of the
normalized eleven seed, the support of that seed bounds its power. -/
theorem core45_seven_large_eleven_power_bound {n b M L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := (11 : ℕ) ^ n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + Q) / 122)
    G.card = 7 → E.card ≤ 4 → (∏ p ∈ S, p) ≤ M → 1022 * (10 ^ 194 * M) < L →
      Q ≤ 122 * M * L ^ 240 := by
  intro P T S G Q E hG hE hSProd hScale
  have hPower := core45_seven_large_eleven_power_bound_of_card h hS hm4 he4 hb hCore hG hSProd hScale
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hSmallPow : (2 : ℕ) ^ 4 ≤ 2 ^ (8 - E.card) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hExponent : (2 : ℕ) ^ 8 - 2 ^ (8 - E.card) ≤ 240 := by omega
  exact hPower.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hExponent))

#print axioms core45_seven_large_eleven_power_bound_of_small_support
#print axioms core45_seven_large_eleven_power_bound_of_card
#print axioms core45_seven_large_eleven_power_bound

end OMA.Erdos1052Z11SevenLargeElevenPowerBound
