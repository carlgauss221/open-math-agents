import Erdos1052Z11FarShortElevenPrimeSeedShapes
import Erdos1052Z11FarSevenLargeBinaryBound
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11FarNinePrimeSeedExclusions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortBinaryPrimeSeedShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (FarShortPrimeSmallSeedShape FarShortEarlierShape farShortSingleFreeMultipliers)
open OMA.Erdos1052Z11FarSevenLargeBinaryBound (core45_far_m_lt_104218_at_seven_large)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_binary_not_dvd)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11FarEighteenNinePrefix (core45_far_nine_in_catalog_at_eighteen)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private small_successor_form single_free_positive from Erdos1052Z11FarShortElevenPrimeSeedShapes
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- A small binary seed divisor has the same three successor families,
with its binary half-index as the order parameter. -/
theorem core45_far_small_binary_seed_shape_with_prime_predecessor {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let s := m / 2
    T.card ≤ 18 → q ∈ S → q ∣ (2 ^ m + 1) / 5 →
      58922351164924629223 ≤ q ∧ q ≤ 10 ^ 34 ∧ 4 * s ∣ q - 1 ∧ FarShortPrimeSmallSeedShape b q := by
  intro P T S m s hCount hq hqX
  let C := coreWith2179742219647188991 b
  change m % 4 = 2 at hm4
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  obtain ⟨_, _, hSCard, hSmall, _⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change S.card = 11 at hSCard
  change ∀ p ∈ S, p ≤ 10 ^ 34 at hSmall
  obtain ⟨U, hU, hUCard, hUList⟩ :=
    core45_far_nine_in_catalog_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have hUS : U ⊆ S := by
    intro p hp
    obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp (hU hp)
    exact Finset.mem_filter.mpr ⟨hpT, hpHi.trans (by decide)⟩
  have hDifference : (S \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
  have hqPrime : q.Prime := (hP q (Finset.mem_sdiff.mp hqT).1).1
  have hqFloor := hFloor q hqT
  have hmHi : m < 104218 := core45_far_m_lt_104218_at_seven_large h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hmLo, hmCase⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  change 5006 ≤ m at hmLo
  change s.Prime ∨ 12530018 ≤ m at hmCase
  have hsPrime : s.Prime := hmCase.resolve_right (by omega)
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 52109 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hRaw : q ∣ 2 ^ (2 * s) + 1 := by
    rw [← hmEq]
    exact hqX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hqPrime
    ((by decide : 5 < 58922351164924629223).trans_le hqFloor) hsPrime hsOdd hRaw
  have hqOut : q ∉ U := fun hqU =>
    far_nine_binary_not_dvd q (hUList q hqU) s hsPrime hsLo hsHi hOrder hRaw
  have hShapeAll (p : ℕ) (hp : p ∈ S) :
      ∃ a j M : ℕ, 1 ≤ a ∧ a ≤ 112 ∧ j ≤ 32 ∧ p + 1 = 2 ^ a * 11 ^ j * M ∧
        (M ∈ farSmallBinaryCoreMultiplierList b ∨
          ∃ d ∈ S, d < p ∧ ∃ f ∈ farShortSingleFreeMultipliers b, M = d * f) := by
    let V := S.filter (fun d => d < p)
    have hVT : V ⊆ T := fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
    have hpRest : p ∈ P \ (C ∪ V) := by
      refine Finset.mem_sdiff.mpr ⟨hpP, ?_⟩
      intro hMem
      rcases Finset.mem_union.mp hMem with hPC | hPV
      · exact hpOut hPC
      · exact (Nat.lt_irrefl p) (Finset.mem_filter.mp hPV).2
    have hpMin (r : ℕ) (hr : r ∈ P \ (C ∪ V)) : p ≤ r := by
      obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
      apply le_of_not_gt
      intro hrLt
      have hrT : r ∈ T := Finset.mem_sdiff.mpr
        ⟨hrP, fun hrC => hrOut (Finset.mem_union_left V hrC)⟩
      have hrS : r ∈ S := Finset.mem_filter.mpr
        ⟨hrT, hrLt.le.trans (Finset.mem_filter.mp hp).2⟩
      exact hrOut (Finset.mem_union_right C (Finset.mem_filter.mpr ⟨hrS, hrLt⟩))
    obtain ⟨a, j, M, ha, haHi, hj, hEq, hM⟩ :=
      small_successor_form hP E hm4 he4 hb hCP hVT (fun d hd => hFloor d (hVT hd))
        hpRest hpMin (hSmall p hp)
    refine ⟨a, j, M, ha, haHi, hj, hEq, hM.imp id ?_⟩
    rintro ⟨d, hd, f, hf, hEq'⟩
    obtain ⟨hdS, hdp⟩ := Finset.mem_filter.mp hd
    exact ⟨d, hdS, hdp, f, hf, hEq'⟩
  obtain ⟨a, j, M, ha, _, hj, hEq, hM⟩ := hShapeAll q hq
  have hFour : 4 ∣ q - 1 := (dvd_mul_right 4 s).trans hOrder
  have haOne := successor_exponent_one (r := 11 ^ j * M) hqPrime.two_le ha hFour
    (by simpa only [Nat.mul_assoc] using hEq)
  have hqEq : q + 1 = 2 * 11 ^ j * M := by simpa only [haOne, pow_one] using hEq
  refine ⟨hqFloor, hSmall q hq, hOrder, j, M, hj, hqEq, ?_⟩
  rcases hM with hCoreM | ⟨z, hzS, hzq, f, hf, hMF⟩
  · exact Or.inl (Or.inl hCoreM)
  by_cases hzU : z ∈ U
  · exact Or.inl (Or.inr ⟨z, hUList z hzU, f, hf, hMF⟩)
  · have hPair : S \ U = {z, q} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_sdiff.mpr ⟨hzS, hzU⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_sdiff.mpr ⟨hq, hqOut⟩
      · rw [hDifference, Finset.card_pair (ne_of_lt hzq)]
    have hzShape : FarShortEarlierShape b z := by
      obtain ⟨a', j', M', ha', haHi', hj', hEq', hM'⟩ := hShapeAll z hzS
      refine ⟨a', j', M', ha', haHi', hj', hEq', hM'.imp id ?_⟩
      rintro ⟨d, hdS, hdz, f', hf', hF'⟩
      have hdU : d ∈ U := by
        by_contra hdOut
        have hdBoth : d ∈ S \ U := Finset.mem_sdiff.mpr ⟨hdS, hdOut⟩
        rw [hPair] at hdBoth
        rcases Finset.mem_insert.mp hdBoth with hdz' | hdq'
        · omega
        · have hEqD := Finset.mem_singleton.mp hdq'
          omega
      exact ⟨d, hUList d hdU, f', hf', hF'⟩
    have hzFloor := hFloor z (Finset.mem_filter.mp hzS).1
    have hzLe : z ≤ M := by
      rw [hMF]
      have hfOne : 1 ≤ f := single_free_positive hb hf
      simpa only [mul_one] using Nat.mul_le_mul_left z hfOne
    have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hzDouble : 2 * z ≤ q + 1 := by
      rw [hqEq]
      exact Nat.mul_le_mul (by simpa only [mul_one] using Nat.mul_le_mul_left 2 hEleven) hzLe
    have hzHi : z ≤ 5 * 10 ^ 33 := by
      have hqHi := hSmall q hq
      norm_num at hqHi ⊢
      omega
    have hjHi : j ≤ 13 := by
      by_contra! hBig
      have hTest : (10 : ℕ) ^ 34 + 1 < 2 * 11 ^ 14 * 58922351164924629223 := by decide
      have hScale := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hBig)
      apply hTest.not_ge
      calc
        _ ≤ (2 * 11 ^ j) * M := Nat.mul_le_mul hScale (hzFloor.trans hzLe)
        _ = q + 1 := hqEq.symm
        _ ≤ _ := Nat.add_le_add_right (hSmall q hq) 1
    have hzT : z ∈ T := (Finset.mem_filter.mp hzS).1
    have hzPrime : z.Prime := (hP z (Finset.mem_sdiff.mp hzT).1).1
    have hzMod : z % 3 = 1 := core45_exterior_mod_three h hS hm4 hb hCore z hzT
    exact Or.inr ⟨z, f, hzFloor, hzHi, hzShape, hf, hMF, hjHi, hzPrime, hzMod⟩

#print axioms core45_far_small_binary_seed_shape_with_prime_predecessor

end OMA.Erdos1052Z11FarShortBinaryPrimeSeedShapes
