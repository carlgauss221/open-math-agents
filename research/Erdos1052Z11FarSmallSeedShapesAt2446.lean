import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11FarSmallSeedShapesAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (far_small_binary_successor_shape_of_factors)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarCoreSeedShapeBelow2764 (far_core_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11FarOneSeedShapeBelow2764 (far_one_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11FarTwoSeedShapeBelow2764 (far_two_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_prime_lt_cut mul_le_cut_of_successor from Erdos1052Z11ExcludeSixLargeThrough1726
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 6000

/-- The three seed indices at eleven exponent 2446 give the corresponding
multiplicative-order constraints on a prime divisor. -/
theorem far_small_seed_divisor_order_at_2446 {m e x : ℕ}
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (he : e = 2446)
    (hmCases : m = 5314 ∨ m = 5318) (hxPrime : x.Prime) (hxLo : 122 < x)
    (hxSeed : x ∣ (2 ^ m + 1) / 5 ∨ x ∣ (1 + 11 ^ e) / 122) :
    ∃ a t : ℕ, (a, t) ∈ ([(2, 2657), (2, 2659), (11, 1223)] : List (ℕ × ℕ)) ∧
      4 * t ∣ x - 1 ∧ x ∣ a ^ (2 * t) + 1 := by
  rcases hxSeed with hxX | hxY
  · have hsCases : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
    have hIndex : (2, m / 2) ∈ ([(2, 2657), (2, 2659), (11, 1223)] : List (ℕ × ℕ)) ∧
        (m / 2).Prime ∧ Odd (m / 2) := by
      rcases hsCases with hs | hs <;> rw [hs]
      all_goals exact ⟨by decide, by norm_num, by decide⟩
    obtain ⟨hsMem, hsPrime, hsOdd⟩ := hIndex
    have hmEq : 2 * (m / 2) = m := by omega
    have hRaw : x ∣ 2 ^ (2 * (m / 2)) + 1 :=
      hmEq.symm ▸ (binary_normalized_dvd_iff hm4 hxPrime (by omega)).1 hxX
    exact ⟨2, m / 2, hsMem, four_mul_index_dvd_prime_sub_one_of_binary_seed
      hxPrime (by omega) hsPrime hsOdd hRaw, hRaw⟩
  · have hRaw : x ∣ 1 + 11 ^ (2 * 1223 : ℕ) := by
      rw [show (2 * 1223 : ℕ) = 2446 by decide, ← he]
      exact (eleven_normalized_dvd_iff he4 hxPrime hxLo).1 hxY
    exact ⟨11, 1223, by decide +kernel, four_mul_index_dvd_prime_sub_one_of_eleven_seed
      hxPrime (by omega) (by norm_num) (by decide) hRaw,
      by simpa only [Nat.add_comm] using hRaw⟩

/-- A small seed divisor in the far case has an exterior divisor of its
successor outside the ranked prefix. -/
theorem core45_far_small_seed_has_exterior_supplier_at_2446 {n b x : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 2446) (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    U ⊆ S → (∀ z ∈ U, z ∈ farNinePrimeList) → x ∈ S \ U → (x ∣ X ∨ x ∣ Y) →
      ∃ d ∈ T \ U, d ∣ x + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  dsimp only
  intro hUS hCat hx hxSeed
  change U ⊆ S at hUS
  change x ∈ S \ U at hx
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hUT : U ⊆ T := hUS.trans hST
  obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
  have hxT := hST hxS
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
  have hxOut : x ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr
    ⟨hxP, fun hxIn => (Finset.mem_union.mp hxIn).elim hxC hxU⟩
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hxFloor := hFloor x hxT
  have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
  have hxSucc := Nat.succ_le_of_lt hxHi
  obtain ⟨a, t, hIndex, hxOrder, hxRaw⟩ :=
    far_small_seed_divisor_order_at_2446 hm4 he4 he hmCases (hP x hxP).1 (by omega) hxSeed
  have hIdx := (by decide +kernel : ∀ i ∈ ([(2, 2657), (2, 2659), (11, 1223)] :
    List (ℕ × ℕ)), i ∈ seedIndicesBelow2764) (a, t) hIndex
  have hxFour := (dvd_mul_right 4 t).trans hxOrder
  change ∃ d ∈ T \ U, d ∣ x + 1
  by_contra hNone
  have hFactors (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11)
      (hrDvd : r ∣ x + 1) : r ∈ C ∪ U := by
    have hrP := (facts hP (supported_eleven (e := n.factorization 11)) E).1
      r hr hrTwo (by simpa using hr11) x hxP hrDvd
    by_cases hrC : r ∈ C
    · exact Finset.mem_union_left _ hrC
    · apply Finset.mem_union_right
      by_contra hrU
      exact hNone ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hrP, hrC⟩, hrU⟩, hrDvd⟩
  rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP hUT
      (fun p hp => hFloor p (hUT hp)) hxOut hFactors hxSucc hxFour with hOnly | hOne | hPair
  · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
    have hM := far_small_binary_core_multiplier_mem hb hF hCard (mul_le_cut_of_successor hxSucc hEq)
    exact far_core_seed_shape_not_dvd_below_2764 hb hIdx hM hj hxFloor hxHi hxOrder (by omega) hxRaw
  · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
    rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
    exact far_one_seed_shape_not_dvd_below_2764 hIdx (hCat d hd) (far_two_free_multiplier_mem hb hF hCard)
      hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
  · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
    rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
    exact far_two_seed_shape_not_dvd_below_2764 hIdx (hCat d hd) (hCat f hf) hNe hj
      (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw

/-- With a single allowed exterior divisor beyond the prefix, the small
seed successor has this divisor and either core factors or one prefix prime. -/
theorem core45_far_small_seed_successor_shape_at_2446 {n b x d : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 2446) (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    U ⊆ S → (∀ z ∈ U, z ∈ farNinePrimeList) → x ∈ S \ U → (x ∣ X ∨ x ∣ Y) →
      d ∈ T \ U → d ∣ x + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ insert d U) →
      (∃ (j : ℕ) (F : Finset ℕ), j ≤ 23 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
        x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
      (∃ z ∈ farNinePrimeList, ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * z) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let V := insert d U
  dsimp only
  intro hUS hCat hx hxSeed hd hdDvd hFactors
  change U ⊆ S at hUS
  change x ∈ S \ U at hx
  change d ∈ T \ U at hd
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
  have hxT := hST hxS
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
  have hdT := (Finset.mem_sdiff.mp hd).1
  obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hdT
  have hdPrime := (hP d hdP).1
  have hxD : x ≠ d := by
    intro hEq
    subst x
    have hOne := Nat.dvd_sub hdDvd (dvd_refl d)
    rw [show d + 1 - d = 1 by omega] at hOne
    exact hdPrime.not_dvd_one hOne
  have hxOut : x ∈ P \ (C ∪ V) := Finset.mem_sdiff.mpr ⟨hxP, fun hxMem =>
    (Finset.mem_union.mp hxMem).elim hxC (fun hxV => (Finset.mem_insert.mp hxV).elim hxD hxU)⟩
  have hVT : V ⊆ T := Finset.insert_subset hdT (hUS.trans hST)
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hxLo := hFloor x hxT
  have hdLo := hFloor d hdT
  have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
  obtain ⟨_, t, _, hxOrder, _⟩ :=
    far_small_seed_divisor_order_at_2446 hm4 he4 he hmCases (hP x hxP).1 (by omega) hxSeed
  have hxFour := (dvd_mul_right 4 t).trans hxOrder
  obtain ⟨hFree, _, _⟩ := free_data b hb
  have hNoCore {F : Finset ℕ} (hF : F ⊆ free b) : ¬ d ∣ ∏ f ∈ F, f := by
    apply hdPrime.prime.not_dvd_finsetProd
    intro f hf hfDvd
    have hfC := hFree (hF hf)
    have hfPrime := (hP f (hCP hfC)).1
    have hEq := (Nat.prime_dvd_prime_iff_eq hdPrime hfPrime).mp hfDvd
    exact hdC (hEq.symm ▸ hfC)
  have hAfterScale {j M : ℕ} (hDvd : d ∣ 2 * 11 ^ j * M) : d ∣ M := by
    refine (hdPrime.dvd_mul.mp hDvd).resolve_left fun hScale => ?_
    rcases hdPrime.dvd_mul.mp hScale with hTwo | hEleven
    · exact (by omega : 2 < d).not_ge (Nat.le_of_dvd (by decide) hTwo)
    · exact (by omega : 11 < d).not_ge (Nat.le_of_dvd (by decide) (hdPrime.dvd_of_dvd_pow hEleven))
  have hEqOfDvd {z : ℕ} (hz : z ∈ V) (hzDvd : d ∣ z) : d = z :=
    (Nat.prime_dvd_prime_iff_eq hdPrime (hP z (Finset.mem_sdiff.mp (hVT hz)).1).1).mp hzDvd
  rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP hVT
      (fun r hr => hFloor r (hVT hr)) hxOut hFactors (Nat.succ_le_of_lt hxHi) hxFour with hOnly | hOne | hPair
  · obtain ⟨j, F, _, hF, _, hEq⟩ := hOnly
    exact False.elim (hNoCore hF (hAfterScale (hEq ▸ hdDvd)))
  · obtain ⟨z, hz, j, F, hj, hF, hCard, hEq⟩ := hOne
    have hDvd : d ∣ z * ∏ f ∈ F, f := hAfterScale (j := j) (by
      rw [← Nat.mul_assoc, ← hEq]
      exact hdDvd)
    have hzDvd := (hdPrime.dvd_mul.mp hDvd).resolve_right (hNoCore hF)
    have hEqD := hEqOfDvd hz hzDvd
    subst z
    exact Or.inl ⟨j, F, hj, hF, hCard, hEq⟩
  · obtain ⟨z, hz, w, hw, hNe, j, hj, hEq⟩ := hPair
    have hDvd : d ∣ z * w := hAfterScale (j := j) (by
      rw [← Nat.mul_assoc, ← hEq]
      exact hdDvd)
    rcases hdPrime.dvd_mul.mp hDvd with hzDvd | hwDvd
    · have hEqD := hEqOfDvd hz hzDvd
      subst z
      have hwU := (Finset.mem_insert.mp hw).resolve_left hNe.symm
      exact Or.inr ⟨w, hCat w hwU, j, hj, hEq⟩
    · have hEqD := hEqOfDvd hw hwDvd
      subst w
      have hzU := (Finset.mem_insert.mp hz).resolve_left hNe
      exact Or.inr ⟨z, hCat z hzU, j, hj,
        by simpa only [Nat.mul_assoc, Nat.mul_comm z d] using hEq⟩

/-- Above the high-divisor cutoff, the remaining successor factors are in
the core and the eleven exponent in the successor is at most eighteen. -/
theorem core45_far_small_seed_successor_shape_of_high_exterior_at_2446
    {n b x d : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 2446) (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    U ⊆ S → (∀ z ∈ U, z ∈ farNinePrimeList) → x ∈ S \ U → (x ∣ X ∨ x ∣ Y) →
      d ∈ T \ U → d ∣ x + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ insert d U) →
      2 ^ 84 - 1 ≤ d →
      ∃ (j : ℕ) (F : Finset ℕ), j ≤ 18 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
        x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f := by
  dsimp only
  intro hUS hCat hx hxSeed hd hdDvd hFactors hdHigh
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hxT := (Finset.mem_filter.mp hxS).1
  have hxP := (Finset.mem_sdiff.mp hxT).1
  have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
  have hxSucc := Nat.succ_le_of_lt hxHi
  rcases core45_far_small_seed_successor_shape_at_2446 h hS hm4 he4 hb hCore hAbsent he hmCases
      hUS hCat hx hxSeed hd hdDvd hFactors with hOnly | hPair
  · obtain ⟨j, F, _, hF, hCard, hEq⟩ := hOnly
    refine ⟨j, F, ?_, hF, hCard, hEq⟩
    by_contra! hj
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show 19 ≤ j by omega)
    have hProduct : 0 < ∏ f ∈ F, f := Finset.prod_pos fun f hf => by
      have hfLo := free_lower b hb f (hF hf)
      omega
    have hLower : 2 * 11 ^ 19 * (2 ^ 84 - 1) ≤ x + 1 := calc
      _ ≤ 2 * 11 ^ j * d := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPow) hdHigh
      _ ≤ 2 * 11 ^ j * d * ∏ f ∈ F, f := Nat.le_mul_of_pos_right _ hProduct
      _ = x + 1 := hEq.symm
    exact (not_le_of_gt (by decide +kernel : (10 : ℕ) ^ 45 < 2 * 11 ^ 19 * (2 ^ 84 - 1)))
      (hLower.trans hxSucc)
  · obtain ⟨z, hz, j, _, hEq⟩ := hPair
    have hzLo := ((CoreTree.valid_spec far_nine_prime_tree_valid).2.2 z hz).1
    have hPow : 1 ≤ (11 : ℕ) ^ j := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have hLower : 2 * (2 ^ 84 - 1) * 58922351164924629223 ≤ x + 1 := calc
      _ ≤ 2 * 11 ^ j * d * z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPow) hdHigh) hzLo
      _ = x + 1 := hEq.symm
    exact ((not_le_of_gt
      (by decide +kernel : (10 : ℕ) ^ 45 < 2 * (2 ^ 84 - 1) * 58922351164924629223))
      (hLower.trans hxSucc)).elim

#print axioms far_small_seed_divisor_order_at_2446
#print axioms core45_far_small_seed_has_exterior_supplier_at_2446
#print axioms core45_far_small_seed_successor_shape_at_2446
#print axioms core45_far_small_seed_successor_shape_of_high_exterior_at_2446

end OMA.Erdos1052Z11FarSmallSeedShapesAt2446
