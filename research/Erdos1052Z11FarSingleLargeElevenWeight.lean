import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSingleLargeElevenWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

private theorem eleven_weight_lt_of_cofactor {e y A k : ℕ}
    (hk : k ≤ e) (hA : 122 * A + 1 < 11 ^ k)
    (hEq : 1 + 11 ^ e = 122 * A * y) : padicValNat 11 (y + 1) < k := by
  by_contra! hWeight
  have hDvd : (11 : ℕ) ^ k ∣ y + 1 :=
    (pow_dvd_pow 11 hWeight).trans pow_padicValNat_dvd
  have hSum : (122 * A) * (y + 1) = 11 ^ e + (122 * A + 1) := by
    rw [mul_add, mul_one, ← hEq]
    ac_rfl
  have hRem : (11 : ℕ) ^ k ∣ 122 * A + 1 := by
    apply (Nat.dvd_add_right (pow_dvd_pow 11 hk)).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd (122 * A)
  exact hA.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hRem)

/-- When the normalized eleven seed has exactly one large exterior prime, its
cofactor is the product of its small exterior support. -/
theorem core45_far_single_large_eleven_cofactor {n b y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let A := ∏ p ∈ S.filter (fun p => p ∣ Y), p
    T.card ≤ 18 → E.card = 1 → y ∈ E →
      0 < A ∧ A ≤ 10 ^ 68 ∧ Y = A * y ∧ 1 + 11 ^ e = 122 * A * y ∧
        padicValNat 11 (y + 1) ≤ 67 := by
  intro P T S G e Y E A hCount hECard hy
  have hSeedDivisor : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  let K := S.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∨ p ∣ 1 + 11 ^ e)
  let J := S.filter (fun p => p ∣ Y)
  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hJK : J ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inr (hpY.trans (Nat.div_dvd_of_dvd hSeedDivisor))⟩
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeS (p : ℕ) (hp : p ∈ S) : p.Prime := hPrimeT p (Finset.mem_filter.mp hp).1
  have hAPos : 0 < A := Finset.prod_pos fun p hp => (hPrimeS p (Finset.mem_filter.mp hp).1).pos
  have hACap : A ≤ 10 ^ 68 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hJK
      (fun p hp _ => (hPrimeS p (Finset.mem_filter.mp hp).1).pos)).trans hKProd
  have hYDivisor : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYProd : (∏ p ∈ T.filter (fun p => p ∣ Y), p) = Y :=
    prime_divisor_filter_product_eq hPrimeT hYDivisor
  have hSingle : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy)
      (by rw [hECard, Finset.card_singleton])).symm
  have hSupport : T.filter (fun p => p ∣ Y) = J ∪ E := by
    ext p
    simp only [J, E, S, G, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpT, hpY⟩
      exact (le_or_gt p (10 ^ 45)).elim (fun hpSmall => Or.inl ⟨⟨hpT, hpSmall⟩, hpY⟩)
        (fun hpLarge => Or.inr ⟨⟨hpT, hpLarge⟩, hpY⟩)
    · rintro (⟨⟨hpT, _⟩, hpY⟩ | ⟨⟨hpT, _⟩, hpY⟩) <;> exact ⟨hpT, hpY⟩
  have hDisjoint : Disjoint J E := Finset.disjoint_left.mpr fun _ hpJ hpE =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpJ).1).2
  have hFact : Y = A * y := by
    rw [hSupport, Finset.prod_union hDisjoint, hSingle, Finset.prod_singleton] at hYProd
    exact hYProd.symm
  have hRawFact : 1 + 11 ^ e = 122 * A * y := calc
    _ = 122 * Y := (Nat.mul_div_cancel' hSeedDivisor).symm
    _ = _ := by rw [hFact, mul_assoc]
  have heLo : 68 ≤ e := by
    have he := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at he
    omega
  have hCorrection : 122 * A + 1 < 11 ^ 68 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 122 hACap) 1).trans_lt
      (by decide +kernel : (122 : ℕ) * 10 ^ 68 + 1 < 11 ^ 68)
  exact ⟨hAPos, hACap, hFact, hRawFact, Nat.le_of_lt_succ
    (eleven_weight_lt_of_cofactor heLo hCorrection hRawFact)⟩

/-- The successor of the sole large prime in the eleven seed has valuation at most 67. -/
theorem core45_far_single_large_eleven_weight_le_67 {n b y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → E.card = 1 → y ∈ E → padicValNat 11 (y + 1) ≤ 67 := by
  intro P T G Y E hCount hECard hy
  exact (core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent
    hCount hECard hy).2.2.2.2

#print axioms core45_far_single_large_eleven_cofactor
#print axioms core45_far_single_large_eleven_weight_le_67

end OMA.Erdos1052Z11FarSingleLargeElevenWeight
