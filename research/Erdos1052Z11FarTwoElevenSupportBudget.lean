import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoElevenSupportBudget

open scoped BigOperators
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private eleven_successor_factorization from Erdos1052Z11FarElevenWeightBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1200

/-- The large eleven factors leave only a cofactor from the small seed support. -/
theorem core45_far_eleven_pair_cofactor {n b y z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → E = {y, z} → y ≠ z →
      ∃ c : ℕ, 1 < c ∧ c ≤ 122 * 10 ^ 68 ∧ 122 * Y = 1 + 11 ^ e ∧ 1 + 11 ^ e = c * y * z := by
  intro P T G e Y E hCount hPair hyz
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let QY := T.filter (fun p => p ∣ Y)
  let K := S.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∨ p ∣ 1 + 11 ^ e)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hSeedDvd := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  change X * Y ∣ ∏ p ∈ T, p at hSeedDvd
  have hQProd : (∏ p ∈ QY, p) = Y :=
    prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hSeedDvd)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hTail : QY \ S = E := by
    ext p
    simp only [QY, S, E, G, Finset.mem_sdiff, Finset.mem_filter, ← not_le]
    tauto
  have hYFactor : (∏ p ∈ S ∩ QY, p) * (y * z) = Y := calc
    _ = (∏ p ∈ S ∩ QY, p) * ∏ p ∈ E, p := by rw [hPair, Finset.prod_pair hyz]
    _ = _ := by rw [← hTail, Finset.inter_comm S QY, Finset.prod_inter_mul_prod_sdiff, hQProd]
  have hSmallSubset : S ∩ QY ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpY⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS,
      Or.inr ((Finset.mem_filter.mp hpY).2.trans (Nat.div_dvd_of_dvd h122))⟩
  have hKCap : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  let D := ∏ p ∈ S ∩ QY, p
  have hDPos : 0 < D :=
    Finset.prod_pos fun p hp => (hPrimeT p (Finset.mem_of_mem_filter _ (Finset.mem_inter.mp hp).1)).pos
  have hDCap : D ≤ 10 ^ 68 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hSmallSubset fun p hp _ =>
      (hPrimeT p (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).pos).trans hKCap
  refine ⟨122 * D, (by decide : 1 < (122 : ℕ)).trans_le (Nat.le_mul_of_pos_right _ hDPos),
    Nat.mul_le_mul_left _ hDCap, hSeed, ?_⟩
  rw [← hSeed, ← hYFactor]
  dsimp only [D]
  ac_rfl

/-- The core and small exteriors account for at most 355 of the eleven valuation. -/
theorem core45_far_eleven_weight_over_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → n.factorization 11 ≤ 355 + ∑ p ∈ G, padicValNat 11 (p + 1) := by
  intro P T G hCount
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 11 (p + 1)
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hCoreWeight : (∑ p ∈ C, w p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hSCard : S.card = 11 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.2.1
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hUpper : (∏ p ∈ S, (p + 1)) < 11 ^ 276 := calc
    _ ≤ ∏ p ∈ S, 2 * p := Finset.prod_le_prod' fun p hp => by
      have := (hP p (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1).1.pos
      omega
    _ = (2 : ℕ) ^ 11 * ∏ p ∈ S, p := by rw [Finset.prod_mul_distrib, Finset.prod_const, hSCard]
    _ ≤ (2 : ℕ) ^ 11 * 10 ^ 284 := Nat.mul_le_mul_left _ hSProd
    _ < 11 ^ 276 := by decide +kernel
  have hSWeight : (∑ p ∈ S, w p) ≤ 275 := by
    by_contra! hLarge
    have hVal : 276 ≤ (∏ p ∈ S, (p + 1)).factorization 11 := by
      rw [eleven_successor_factorization]
      exact hLarge
    have hPos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
    have hDvd : (11 : ℕ) ^ 276 ∣ ∏ p ∈ S, (p + 1) :=
      ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hPos.ne').mpr hVal
    exact hUpper.not_ge (Nat.le_of_dvd hPos hDvd)
  have hTSum : (∑ p ∈ T, w p) = (∑ p ∈ S, w p) + ∑ p ∈ G, w p := by
    symm
    simpa only [S, G, not_le] using Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have heEq : n.factorization 11 = ∑ p ∈ P, w p := core45_eleven_weight_eq hP hBalance hm4 he4
  rw [← Finset.sum_sdiff (f := w) hCP] at heEq
  change n.factorization 11 = (∑ p ∈ T, w p) + ∑ p ∈ C, w p at heEq
  rw [hTSum] at heEq
  change n.factorization 11 ≤ 355 + ∑ p ∈ G, w p
  omega

#print axioms core45_far_eleven_pair_cofactor
#print axioms core45_far_eleven_weight_over_large

end OMA.Erdos1052Z11FarTwoElevenSupportBudget
