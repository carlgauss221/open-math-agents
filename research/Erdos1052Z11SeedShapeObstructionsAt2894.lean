import Erdos1052Z11SeedShapesAt2894
import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764

namespace OMA.Erdos1052Z11SeedShapeObstructionsAt2894

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11SeedShapesAt2894
  (seedIndicesAt2894 far_core_seed_shape_not_dvd_at_2894 far_one_seed_shape_not_dvd_at_2894
    far_two_seed_shape_not_dvd_at_2894 near_core_eleven_shape_not_dvd_at_2894
    near_one_eleven_shape_not_dvd_at_2894 near_two_eleven_shape_not_dvd_at_2894)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (available_factors_data)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes
  (small_binary_successor_shape_for_cover_of_factors far_small_binary_successor_shape_of_factors)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_prime_lt_cut mul_le_cut_of_successor from Erdos1052Z11ExcludeSixLargeThrough1726
open private close_mem_exterior from Erdos1052Z11NearSevenSmallExteriorProduct
open OMA.Erdos1052Z11FarCoreSeedShapeBelow2764 (far_core_seed_shape_not_dvd_below_2764)

open OMA.Erdos1052Z11FarOneSeedShapeBelow2764 (far_one_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11FarTwoSeedShapeBelow2764 (far_two_seed_shape_not_dvd_below_2764)

open OMA.Erdos1052Z11NearCoreSeedShapeBelow2764 (near_core_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11NearOneSeedShapeBelow2764 (near_one_seed_shape_not_dvd_below_2764)

open OMA.Erdos1052Z11NearTwoSeedShapeBelow2764 (near_two_seed_shape_not_dvd_below_2764)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

private theorem four_mul_index_dvd_of_raw_seed {a t x : ℕ}
    (hBase : a = 2 ∨ a = 11) (htPrime : t.Prime) (htOdd : Odd t)
    (hxPrime : x.Prime) (hxFloor : 58922351164924629223 ≤ x)
    (hxRaw : x ∣ a ^ (2 * t) + 1) : 4 * t ∣ x - 1 := by
  rcases hBase with rfl | rfl
  · exact four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime (by omega) htPrime htOdd hxRaw
  · exact four_mul_index_dvd_prime_sub_one_of_eleven_seed hxPrime (by omega) htPrime htOdd
      (by simpa only [Nat.add_comm] using hxRaw)

/-- The core and far prefix cannot supply all the odd factors of the
   successor of a small seed divisor at a checked index. -/
theorem core45_far_seed_shape_obstruction_at_2894 {n b x a t : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hTag : (a, t) ∈ seedIndicesBelow2764 ∨ (a, t) ∈ seedIndicesAt2894)
    (hBase : a = 2 ∨ a = 11) (htPrime : t.Prime) (htOdd : Odd t)
    (hxRaw : x ∣ a ^ (2 * t) + 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    U ⊆ S → (∀ p ∈ U, p ∈ farNinePrimeList) → x ∈ S \ U →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ U) → False := by
  intro P C T S hUS hCat hx hFactors
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hxT := hST hxS
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
  have hxOut : x ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr ⟨hxP, fun hxIn =>
    (Finset.mem_union.mp hxIn).elim hxC (Finset.mem_sdiff.mp hx).2⟩
  have hxFloor := hFloor x hxT
  have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
  have hxSucc := Nat.succ_le_of_lt hxHi
  have hxOrder := four_mul_index_dvd_of_raw_seed hBase htPrime htOdd (hP x hxP).1 hxFloor hxRaw
  have hFour := (dvd_mul_right 4 t).trans hxOrder
  rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP
      (hUS.trans hST) (fun p hp => hFloor p (hST (hUS hp))) hxOut hFactors hxSucc hFour with
      hOnly | hOne | hPair
  · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
    have hM := far_small_binary_core_multiplier_mem hb hF hCard (mul_le_cut_of_successor hxSucc hEq)
    rcases hTag with hOld | hIdx
    · exact far_core_seed_shape_not_dvd_below_2764 hb hOld hM hj hxFloor hxHi hxOrder (by omega) hxRaw
    · exact far_core_seed_shape_not_dvd_at_2894 hb hIdx hM hj hxFloor hxHi hxOrder (by omega) hxRaw
  · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
    rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
    rcases hTag with hOld | hIdx
    · exact far_one_seed_shape_not_dvd_below_2764 hOld (hCat d hd) (far_two_free_multiplier_mem hb hF hCard)
        hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    · exact far_one_seed_shape_not_dvd_at_2894 hIdx (hCat d hd) (far_two_free_multiplier_mem hb hF hCard)
        hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
  · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
    rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
    rcases hTag with hOld | hIdx
    · exact far_two_seed_shape_not_dvd_below_2764 hOld (hCat d hd) (hCat f hf) hNe hj
        (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    · exact far_two_seed_shape_not_dvd_at_2894 hIdx (hCat d hd) (hCat f hf) hNe hj
        (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw

/-- In the near case the cover uses the core enlarged by the close prime. -/
theorem core45_near_seed_shape_obstruction_at_2894 {n b c x a t : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcDvd : c ∣ n) (hxNe : x ≠ c)
    (hTag : (a, t) ∈ seedIndicesBelow2764 ∨ (a = 11 ∧ t = 1447))
    (hBase : a = 2 ∨ a = 11) (htPrime : t.Prime) (htOdd : Odd t)
    (hxRaw : x ∣ a ^ (2 * t) + 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → U ⊆ S → (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) → x ∈ S \ U →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ U) → False := by
  intro P C T S hCount hUS hCat hx hFactors
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hxS := (Finset.mem_sdiff.mp hx).1
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hST hxS)
  let D := insert c C
  let V := U.erase c
  have hcP : c ∈ P := (Finset.mem_sdiff.mp (close_mem_exterior h hb hc hcDvd)).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  have hV (p : ℕ) (hp : p ∈ V) : p ∈ P \ D := by
    obtain ⟨hpNe, hpU⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hST (hUS hpU))
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD => (Finset.mem_insert.mp hpD).elim hpNe hpC⟩
  have hxD : x ∈ P \ D :=
    Finset.mem_sdiff.mpr ⟨hxP, fun hxD => (Finset.mem_insert.mp hxD).elim hxNe hxC⟩
  have hxOut : x ∈ P \ (D ∪ V) := Finset.mem_sdiff.mpr ⟨hxP,
    fun hxIn => (Finset.mem_union.mp hxIn).elim (Finset.mem_sdiff.mp hxD).2
      (fun hxV => (Finset.mem_sdiff.mp hx).2 (Finset.mem_of_mem_erase hxV))⟩
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, hpList, _, _, _, _,
    _, _, _, _, _, _, _, hpMin, _⟩ :=
    core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcDvd hCount
  have hFloor (q : ℕ) (hq : q ∈ P \ D) : 58922351164924629223 ≤ q :=
    (near_first_candidate_floor (p := p) hb hc hpList).trans (hpMin q hq)
  have hVCat (q : ℕ) (hq : q ∈ V) : q ∈ nearNinePrimeList := by
    refine (hCat q (Finset.mem_of_mem_erase hq)).resolve_left fun hqClose => ?_
    have hQSmall : q < 58922351164924629223 := by fin_cases hqClose <;> decide +kernel
    exact hQSmall.not_ge (hFloor q (hV q hq))
  have hxFloor := hFloor x hxD
  have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
  have hxSucc := Nat.succ_le_of_lt hxHi
  have hxOrder := four_mul_index_dvd_of_raw_seed hBase htPrime htOdd (hP x hxP).1 hxFloor hxRaw
  have hFour := (dvd_mul_right 4 t).trans hxOrder
  have hFactorsD (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11)
      (hrDvd : r ∣ x + 1) : r ∈ D ∪ V := by
    rcases Finset.mem_union.mp (hFactors r hr hrTwo hr11 hrDvd) with hrC | hrU
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hrC)
    · rcases eq_or_ne r c with rfl | hrNe
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrNe, hrU⟩)
  obtain ⟨_, hAvailable, hNo11, hCover, hCoreFloor⟩ := available_factors_data hb hc
  rcases small_binary_successor_shape_for_cover_of_factors hP E hm4 he4 hDP
      hAvailable hNo11 hCover hCoreFloor hV (fun q hq => hFloor q (hV q hq))
      hxOut hFactorsD hxSucc hFour with hOnly | hOne | hPair
  · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
    rcases hTag with hOld | ⟨rfl, rfl⟩
    · exact near_core_seed_shape_not_dvd_below_2764 hb hc hOld hF hCard hj hxFloor hxHi
        hxOrder (by omega) hxRaw
    · exact near_core_eleven_shape_not_dvd_at_2894 hb hc hF hCard hj hxFloor hxHi
        hxOrder (by omega) hxRaw
  · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
    rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
    rcases hTag with hOld | ⟨rfl, rfl⟩
    · exact near_one_seed_shape_not_dvd_below_2764 hb hc hOld (hVCat d hd)
        hF hCard hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    · exact near_one_eleven_shape_not_dvd_at_2894 hb hc (hVCat d hd)
        hF hCard hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
  · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
    rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
    rcases hTag with hOld | ⟨rfl, rfl⟩
    · exact near_two_seed_shape_not_dvd_below_2764 hOld (hVCat d hd) (hVCat f hf) hNe hj
        (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    · exact near_two_eleven_shape_not_dvd_at_2894 (hVCat d hd) (hVCat f hf) hNe hj
        (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw

#print axioms core45_far_seed_shape_obstruction_at_2894
#print axioms core45_near_seed_shape_obstruction_at_2894

end OMA.Erdos1052Z11SeedShapeObstructionsAt2894
