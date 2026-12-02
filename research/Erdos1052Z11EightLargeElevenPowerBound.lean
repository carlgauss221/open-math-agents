import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11MixedDenominatorFourFactorProduct
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11EightLargeElevenPowerBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorFourFactorProduct (mixed_denominator_factor_product_le_of_large_of_card)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 14000
set_option maxHeartbeats 5500000

/-- Known large eleven factors contribute their own product bound. The ranks
of the remaining factors bound the rest when the eleven power is large. -/
theorem core45_eleven_power_bound_of_remaining_large_factors {n b M K L r : ℕ} {F : Finset ℕ}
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
    G.card + 1 = r → F ⊆ E → (∏ p ∈ F, p) ≤ K → (∏ p ∈ S, p) ≤ M →
    2 * (2 ^ (r + 1) - 1) * (10 ^ 194 * M) < L →
    Q ≤ L ^ (2 ^ (r - 1)) ∨ Q ≤ 122 * M * K * L ^ (2 ^ r - 2 ^ (r - (E \ F).card)) := by
  intro P T S G Q E hG hFE hFProd hSProd hScale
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
  have hSmallY : (∏ p ∈ S₁, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => (hPrime p (Finset.mem_of_mem_filter _ hp)).pos)).trans hSProd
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
  have hSupport : Q ≤ 122 * M * K * (∏ p ∈ E \ F, p) := calc
    Q ≤ 1 + Q := Nat.le_add_left _ _
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = 122 * (∏ p ∈ S₁, p) * (∏ p ∈ E, p) := by rw [← hYProd, mul_assoc]
    _ = 122 * (∏ p ∈ S₁, p) * (∏ p ∈ F, p) * (∏ p ∈ E \ F, p) := by
      rw [← Finset.prod_sdiff hFE]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hSmallY) hFProd)
  by_cases hQ : L ^ (2 ^ (r - 1)) ≤ Q
  · have hQMem : Q ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hQNot : Q ∉ G := by
      intro hQG
      have hP := hPrime Q (Finset.mem_of_mem_filter _ hQG)
      change Nat.Prime (11 ^ e) at hP
      have hExp := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) hP).mp rfl).2
      omega
    have hESub : E \ F ⊆ D.erase Q := by
      intro p hp
      have hpG := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
      exact Finset.mem_erase.mpr
        ⟨fun hEq => hQNot (hEq ▸ hpG), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpG)⟩
    obtain ⟨hDCard, hDPos, hR, hDen, hBalance⟩ :=
      core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
    change D.card = G.card + 2 at hDCard
    have hCard : D.card = r + 1 := by omega
    have hProd := mixed_denominator_factor_product_le_of_large_of_card (r := r)
      hCard hQMem hQ hESub hDPos hR ((Nat.mul_le_mul_left _ hDen).trans_lt hScale) hBalance
    exact Or.inr (hSupport.trans (Nat.mul_le_mul_left _ hProd))
  · exact Or.inl (lt_of_not_ge hQ).le

/-- The support of the normalized eleven seed and the ranks of its large
factors bound the eleven power. -/
theorem core45_eleven_power_bound_of_large_count {n b M L r : ℕ}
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
    G.card + 1 = r → 1 ≤ E.card → (∏ p ∈ S, p) ≤ M →
    2 * (2 ^ (r + 1) - 1) * (10 ^ 194 * M) < L →
    Q ≤ 122 * M * L ^ (2 ^ r - 2 ^ (r - E.card)) := by
  intro P T S G Q E hG hE hSProd hScale
  rcases core45_eleven_power_bound_of_remaining_large_factors (F := ∅) (K := 1)
    h hS hm4 he4 hb hCore hG (Finset.empty_subset E) (by simp) hSProd hScale with hSmall | hLarge
  · have hMPos : 0 < M := (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))).pos).trans_le hSProd
    have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
    have hr : 1 ≤ r := by omega
    have hSmallPow : (2 : ℕ) ^ (r - E.card) ≤ 2 ^ (r - 1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_left hE r)
    have hPowSucc : (2 : ℕ) ^ (r - 1) * 2 = 2 ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    have hExponent : (2 : ℕ) ^ (r - 1) ≤ 2 ^ r - 2 ^ (r - E.card) := by omega
    exact hSmall.trans
      ((Nat.pow_le_pow_right hL hExponent).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hMPos)))
  · change Q ≤ 122 * M * 1 * L ^ (2 ^ r - 2 ^ (r - (E \ ∅).card)) at hLarge
    simpa only [Finset.sdiff_empty, mul_one] using hLarge

/-- The rank bound specialized to eight large exteriors. -/
theorem core45_eight_large_eleven_power_bound_of_card {n b M L : ℕ}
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
    G.card = 8 → 1 ≤ E.card → (∏ p ∈ S, p) ≤ M →
    2046 * (10 ^ 194 * M) < L → Q ≤ 122 * M * L ^ (2 ^ 9 - 2 ^ (9 - E.card)) := by
  intro P T S G Q E hG hE hSProd hScale
  have hRanks : G.card + 1 = 9 := by rw [hG]
  exact core45_eleven_power_bound_of_large_count (r := 9)
    h hS hm4 he4 hb hCore hRanks hE hSProd hScale

#print axioms core45_eleven_power_bound_of_remaining_large_factors
#print axioms core45_eleven_power_bound_of_large_count
#print axioms core45_eight_large_eleven_power_bound_of_card

end OMA.Erdos1052Z11EightLargeElevenPowerBound
