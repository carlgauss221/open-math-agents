import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarLateSuccessorShapes
import Erdos1052Z11FarLateCoreMultipliers
import Erdos1052Z11FarNinthCorePrimeCatalog
import Erdos1052Z11FarNinthSourcePrimeCatalog
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTinyExteriorAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarLateSuccessorShapes (far_late_successor_shape)
open OMA.Erdos1052Z11FarLateCoreMultipliers (far_late_core_multiplier_mem)
open OMA.Erdos1052Z11FarNinthCorePrimeCatalog (far_ninth_core_candidate_mem)
open OMA.Erdos1052Z11FarNinthSourcePrimeCatalog (far_ninth_source_candidate_mem)
open OMA.Erdos1052Z11FarNineCatalogData
  (farEighthPrimeList farEighthPrimeTree farNinePrimeList farNinePrimeTree)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free_lower from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private two_le_successor_coefficient from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private def farExtraSourceCheck (d : ℕ) : Bool :=
  let x := 2 * d - 1
  if x ≤ 201 * 10 ^ 26 ∧ farEighthPrimeTree.contains d ≠ true then
    decide (2718528599524567118331682813 ≤ d) &&
      (farNinePrimeTree.contains x || decide (5 ∣ x ∨ 47 ∣ x))
  else true

private theorem far_extra_sources_checked :
    farNinePrimeList.all farExtraSourceCheck = true := by
  decide +kernel

private theorem far_extra_source_data {d : ℕ} (hd : d ∈ farNinePrimeList)
    (hOutside : farEighthPrimeTree.contains d ≠ true) (hSmall : 2 * d - 1 ≤ 201 * 10 ^ 26) :
    2718528599524567118331682813 ≤ d ∧
      ((2 * d - 1) ∈ farNinePrimeList ∨ 5 ∣ 2 * d - 1 ∨ 47 ∣ 2 * d - 1) := by
  have hRow := List.all_eq_true.mp far_extra_sources_checked d hd
  simp only [farExtraSourceCheck, if_pos (And.intro hSmall hOutside), Bool.and_eq_true,
    Bool.or_eq_true_iff, decide_eq_true_eq] at hRow
  exact ⟨hRow.1, hRow.2.imp CoreTree.mem_of_contains id⟩

private theorem far_source_in_nine_through_201e26 {x d a j : ℕ}
    (hPrime : x.Prime) (hxFloor : 58922351164924629223 ≤ x)
    (hxBound : x ≤ 201 * 10 ^ 26) (hxMod : x % 3 = 1) (hdMod : d % 3 = 1)
    (hd : d ∈ farNinePrimeList) (ha : 1 ≤ a) (hj : j ≤ 8)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) : x ∈ farNinePrimeList := by
  by_cases hEarly : farEighthPrimeTree.contains d = true
  · exact far_ninth_source_candidate_mem hPrime hxFloor (hxBound.trans_lt (by decide +kernel))
      (CoreTree.mem_of_contains hEarly) ha hj hShape
  have hxSucc : x + 1 ≤ 201 * 10 ^ 26 + 1 := Nat.succ_le_succ hxBound
  have hCoeff (k : ℕ) (hk : k ≤ 2 ^ a * 11 ^ j) : k * d ≤ 201 * 10 ^ 26 + 1 :=
    (Nat.mul_le_mul_right d hk).trans (hShape ▸ hxSucc)
  have hdSmall : 2 * d - 1 ≤ 201 * 10 ^ 26 := by
    have hTwice := hCoeff 2 (two_le_successor_coefficient ha)
    omega
  obtain ⟨hdFloor, hCases⟩ := far_extra_source_data hd hEarly hdSmall
  have haMax : a ≤ 2 := by
    by_contra! hLarge
    have hEight : 8 ≤ (2 : ℕ) ^ a * 11 ^ j :=
      (show (2 : ℕ) ^ 3 ≤ 2 ^ a from Nat.pow_le_pow_right Nat.zero_lt_two hLarge).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact (by decide +kernel : ¬ 8 * 2718528599524567118331682813 ≤ 201 * 10 ^ 26 + 1)
      ((Nat.mul_le_mul_left 8 hdFloor).trans (hCoeff 8 hEight))
  have hjZero : j = 0 := by
    by_contra hNZ
    have hEleven : 11 ≤ (2 : ℕ) ^ a * 11 ^ j :=
      (show (11 : ℕ) ^ 1 ≤ 11 ^ j from
        Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hNZ)).trans
          (Nat.le_mul_of_pos_left _ (by positivity))
    exact (by decide +kernel : ¬ 11 * 2718528599524567118331682813 ≤ 201 * 10 ^ 26 + 1)
      ((Nat.mul_le_mul_left 11 hdFloor).trans (hCoeff 11 hEleven))
  have haOne : a = 1 := by
    by_contra hNotOne
    have haTwo : a = 2 := by omega
    have hFour : x + 1 = 4 * d := by
      simpa only [haTwo, hjZero, pow_zero, mul_one, (by decide : (2 : ℕ) ^ 2 = 4)] using hShape
    omega
  have hxEq : x = 2 * d - 1 := by
    have hTwice : x + 1 = 2 * d := by
      simpa only [haOne, hjZero, pow_one, pow_zero, mul_one] using hShape
    omega
  rw [← hxEq] at hCases
  rcases hCases with hx | hFive | hFortySeven
  · exact hx
  · rcases hPrime.eq_one_or_self_of_dvd 5 hFive with hEq | hEq <;> omega
  · rcases hPrime.eq_one_or_self_of_dvd 47 hFortySeven with hEq | hEq <;> omega

/-- Through the wider cutoff, every exterior of either far profile belongs
to the nine-prime catalogue, regardless of rank. -/
theorem core45_far_exterior_mem_nine_through_201e26 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ x ∈ T, x ≤ 201 * 10 ^ 26 → x ∈ farNinePrimeList := by
  intro P T x
  let C := coreWith2179742219647188991 b
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor : ∀ p ∈ T, 58922351164924629223 ≤ p :=
    far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hMod : ∀ p ∈ T, p % 3 = 1 := core45_exterior_mod_three h hS hm4 hb hCore
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxT hxBound
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
    let U := T.filter (fun d => d < x)
    have hUP : U ⊆ P := fun _ hd => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1
    have hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d :=
      fun d hd => hFloor d (Finset.mem_filter.mp hd).1
    have hxOut : x ∉ C ∪ U := by
      intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hxC hx
      · exact (lt_irrefl x) (Finset.mem_filter.mp hx).2
    have hFactors (d : ℕ) (hdPrime : d.Prime) (hdTwo : d ≠ 2) (hdEleven : d ≠ 11)
        (hdDvd : d ∣ x + 1) : d ∈ C ∪ U := by
      by_cases hdC : d ∈ C
      · exact Finset.mem_union_left _ hdC
      · have hdP := (facts hP supported_eleven E).1 d hdPrime hdTwo
          (by simpa only [Finset.mem_singleton] using hdEleven) x hxP hdDvd
        have hdLt : d < x := by
          have hTwice := two_mul_le hdPrime hdTwo hxPrime hxTwo hdDvd
          have hxFloor := hFloor x hxT
          omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hdP, hdC⟩, hdLt⟩)
    have hxHi : x < 18 * 10 ^ 28 := hxBound.trans_lt (by decide +kernel)
    have hxSucc : x + 1 ≤ 18 * 10 ^ 28 := Nat.succ_le_of_lt hxHi
    rcases far_late_successor_shape hP E hm4 he4 hb hCP hUP hUFloor
        hxP hxOut hFactors hxHi with hCoreCase | hSource | hMixed
    · obtain ⟨a, j, F, ha, hj, hF, hShape⟩ := hCoreCase
      have hMulBound : 2 * (∏ d ∈ F, d) ≤ 18 * (10 : ℕ) ^ 28 :=
        (Nat.mul_le_mul_right _ (two_le_successor_coefficient ha)).trans (hShape ▸ hxSucc)
      exact far_ninth_core_candidate_mem hb hxPrime (hFloor x hxT) hxHi ha hj
        (far_late_core_multiplier_mem hb hF hMulBound) hShape
    · obtain ⟨d, hd, a, j, ha, hj, hShape⟩ := hSource
      obtain ⟨hdT, hdLt⟩ := Finset.mem_filter.mp hd
      exact far_source_in_nine_through_201e26 hxPrime (hFloor x hxT) hxBound (hMod x hxT)
        (hMod d hdT) (ih d hdLt hdT (hdLt.le.trans hxBound)) ha hj hShape
    · obtain ⟨d, hd, f, hf, hShape⟩ := hMixed
      have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hUFloor d hd))
        (free_lower b hb f hf)
      have hUpper : 2 * d * f ≤ 201 * 10 ^ 26 + 1 := hShape ▸ Nat.succ_le_succ hxBound
      exact False.elim ((by decide +kernel :
        ¬ 2 * 58922351164924629223 * 907039141 ≤ 201 * 10 ^ 26 + 1) (hLower.trans hUpper))

/-- At the smaller cutoff, the same result takes values in the eight-prime catalogue. -/
theorem core45_far_exterior_mem_eight_through_4e26 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ x ∈ T, x ≤ 4 * 10 ^ 26 → x ∈ farEighthPrimeList := by
  intro P T x hx hBound
  have hxNine := core45_far_exterior_mem_nine_through_201e26 h hS hm4 he4 hb hCore hAbsent x hx
    (hBound.trans (by decide +kernel))
  by_cases hEarly : farEighthPrimeTree.contains x = true
  · exact CoreTree.mem_of_contains hEarly
  have hxSmall : 2 * x - 1 ≤ 201 * 10 ^ 26 := by omega
  have hxFloor := (far_extra_source_data hxNine hEarly hxSmall).1
  omega

#print axioms core45_far_exterior_mem_nine_through_201e26
#print axioms core45_far_exterior_mem_eight_through_4e26

end OMA.Erdos1052Z11FarTinyExteriorAt2446
