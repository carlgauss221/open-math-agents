import Erdos1052Z11ThreeBinaryHalvesThrough1294
import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11FarCoreSeedShapeThrough1294
import Erdos1052Z11FarOneSeedShapeThrough1294
import Erdos1052Z11FarTwoSeedShapeThrough1294
import Erdos1052Z11SixLargeElevenGapAfter1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeSixLargeThrough1294

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeBinaryHalvesThrough1294 (core45_three_binary_halves_through_1294)
open OMA.Erdos1052Z11SixLargeElevenCasesBelow1294 (core45_eleven_cases_below_1294_at_six_large)
open OMA.Erdos1052Z11SixLargeSupportThrough1294 (core45_six_large_support_through_1294)
open OMA.Erdos1052Z11CountsThrough1294 (core45_far_eighteen_prefix_through_1294)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (far_small_binary_successor_shape)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294 (farSeedIndicesThrough1294)
open OMA.Erdos1052Z11FarCoreSeedShapeThrough1294 (far_core_seed_shape_not_dvd_through_1294)
open OMA.Erdos1052Z11FarOneSeedShapeThrough1294 (far_one_seed_shape_not_dvd_through_1294)
open OMA.Erdos1052Z11FarTwoSeedShapeThrough1294 (far_two_seed_shape_not_dvd_through_1294)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenGapAfter1294 (six_large_eleven_half_ge_787_of_gt_647)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 1400

private theorem binary_half_facts {s : ℕ} (h : s = 2557 ∨ s = 2657 ∨ s = 2659) :
    (2, s) ∈ farSeedIndicesThrough1294 ∧ s.Prime ∧ Odd s := by
  rcases h with rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel, by norm_num, by decide +kernel⟩

private theorem eleven_half_facts {t : ℕ} (h : t = 569 ∨ t = 607 ∨ t = 647) :
    (11, t) ∈ farSeedIndicesThrough1294 ∧ t.Prime ∧ Odd t := by
  rcases h with rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel, by norm_num, by decide +kernel⟩

/-- The least exterior beyond the nine small catalog primes would divide a seed.
All successor shapes for such a prime are excluded through eleven exponent 1294. -/
theorem core45_eleven_gt_1294_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 1294 < n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 → 1294 < e
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  intro hCount hG
  by_contra! heHi
  obtain ⟨hAbsent, hT, _, U, hUS, hUCard, hUCatalog, hTailSeed⟩ :=
    core45_far_eighteen_prefix_through_1294 h hS hm4 he4 hb hCore heHi hCount hG
  have hGCard : G.card = 6 :=
    (core45_six_large_support_through_1294 h hS hm4 he4 hb hCore heHi hCount hG).1
  change T.card = 18 at hT
  change U ⊆ S at hUS
  change ∀ p ∈ S \ U, p ∣ X ∨ p ∣ Y at hTailSeed
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmallCard : S.card = 12 := by omega
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSmallRest : (S \ U).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hUS, hSmallCard, hUCard]
    decide)
  let R := T \ U
  have hSmallInRest : S \ U ⊆ R := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hST (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  obtain ⟨q, hq⟩ := hSmallRest
  have hNE : R.Nonempty := ⟨q, hSmallInRest hq⟩
  let x := R.min' hNE
  have hxR : x ∈ R := Finset.min'_mem R hNE
  have hxT : x ∈ T := (Finset.mem_sdiff.mp hxR).1
  have hxNotU : x ∉ U := (Finset.mem_sdiff.mp hxR).2
  have hRest : R = P \ (C ∪ U) := by
    ext p
    simp only [R, T, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  have hxOut : x ∈ P \ (C ∪ U) := hRest ▸ hxR
  have hxMin (p : ℕ) (hp : p ∈ P \ (C ∪ U)) : x ≤ p :=
    Finset.min'_le R p (hRest.symm ▸ hp)
  have hqHi : q ≤ 10 ^ 45 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  have hxLe : x ≤ 10 ^ 45 := (Finset.min'_le R q (hSmallInRest hq)).trans hqHi
  have hxSeed := hTailSeed x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxLe⟩, hxNotU⟩)
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxPrime, hxTwo⟩ := hP x (Finset.mem_sdiff.mp hxOut).1
  have hxMod := Nat.odd_iff.mp (hxPrime.odd_of_ne_two hxTwo)
  have hxHi : x < 10 ^ 45 := by
    have hEven : (10 ^ 45 : ℕ) % 2 = 0 := by decide +kernel
    omega
  have hxSucc : x + 1 ≤ 10 ^ 45 := Nat.succ_le_of_lt hxHi
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hxFloor : 58922351164924629223 ≤ x := hFloor x hxT
  have hUFloor : ∀ p ∈ U, 58922351164924629223 ≤ p :=
    fun p hp => hFloor p (hST (hUS hp))
  have hxOrder : ∃ a t : ℕ, (a, t) ∈ farSeedIndicesThrough1294 ∧
      4 * t ∣ x - 1 ∧ x ∣ a ^ (2 * t) + 1 := by
    rcases hxSeed with hxX | hxY
    · let s := m / 2
      have hs : s = 2557 ∨ s = 2657 ∨ s = 2659 :=
        core45_three_binary_halves_through_1294 h hS hm4 he4 hb hCore heHi hCount hG
      obtain ⟨hsMem, hsPrime, hsOdd⟩ := binary_half_facts hs
      have hmEq : 2 * s = m := by dsimp only [s]; omega
      have hxRaw : x ∣ 2 ^ (2 * s) + 1 :=
        hmEq.symm ▸ hxX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      exact ⟨2, s, hsMem, four_mul_index_dvd_prime_sub_one_of_binary_seed
        hxPrime (by omega) hsPrime hsOdd hxRaw, hxRaw⟩
    · let t := e / 2
      have he : e = 1138 ∨ e = 1214 ∨ e = 1294 := by
        by_cases heLast : e = 1294
        · exact Or.inr (Or.inr heLast)
        · have hCases := core45_eleven_cases_below_1294_at_six_large
            h hS hm4 he4 hb hCore hCount hG (by change e < 1294; omega)
          exact hCases.imp_right Or.inl
      have ht : t = 569 ∨ t = 607 ∨ t = 647 := by dsimp only [t]; omega
      obtain ⟨htMem, htPrime, htOdd⟩ := eleven_half_facts ht
      have heEq : 2 * t = e := by dsimp only [t]; omega
      have h122 : 122 ∣ 1 + 11 ^ e := by
        rcases he with he | he | he <;> rw [he] <;> decide +kernel
      have hxRaw : x ∣ 1 + 11 ^ (2 * t) :=
        heEq.symm ▸ hxY.trans (Nat.div_dvd_of_dvd h122)
      exact ⟨11, t, htMem, four_mul_index_dvd_prime_sub_one_of_eleven_seed
        hxPrime (by omega) htPrime htOdd hxRaw, by simpa only [Nat.add_comm] using hxRaw⟩
  obtain ⟨a, t, hIdx, hxOrd, hxDvd⟩ := hxOrder
  have hFour : 4 ∣ x - 1 := (dvd_mul_right 4 t).trans hxOrd
  have hBound (j M : ℕ) (hEq : x + 1 = 2 * 11 ^ j * M) : 2 * M ≤ 10 ^ 45 := calc
    _ ≤ (2 * 11 ^ j) * M :=
      Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide)))
    _ = x + 1 := hEq.symm
    _ ≤ _ := hxSucc
  rcases far_small_binary_successor_shape hP hBalance hm4 he4 hb hCoreP
      (hUS.trans hST) hUFloor hxOut hxMin hxSucc hFour with hOnly | hOne | hTwo
  · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
    have hM := far_small_binary_core_multiplier_mem hb hF hCard (hBound _ _ hEq)
    have hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1 := by omega
    exact far_core_seed_shape_not_dvd_through_1294 hb hIdx hM hj hxFloor hxHi hxOrd hxEq hxDvd
  · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
    let M := ∏ f ∈ F, f
    have hM := far_two_free_multiplier_mem hb hF hCard
    have hShape : x + 1 = (2 * 11 ^ j) * (d * M) := by
      rw [hEq]
      simp only [M, Nat.mul_assoc]
    have hxEq : x = 2 * 11 ^ j * (d * M) - 1 := by omega
    exact far_one_seed_shape_not_dvd_through_1294 hIdx (hUCatalog d hd) hM hj
      (hBound _ _ hShape) hxFloor hxHi hxOrd hxEq hxDvd
  · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hTwo
    have hShape : x + 1 = (2 * 11 ^ j) * (d * f) := by
      rw [hEq, Nat.mul_assoc]
    have hxEq : x = 2 * 11 ^ j * (d * f) - 1 := by omega
    exact far_two_seed_shape_not_dvd_through_1294 hIdx (hUCatalog d hd) (hUCatalog f hf) hNe hj
      (hBound _ _ hShape) hxFloor hxHi hxOrd hxEq hxDvd

/-- The next half-index in the certified eleven catalog is 787. -/
theorem core45_eleven_ge_1574_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 1574 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  have he := core45_eleven_gt_1294_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hMem := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hIndex := six_large_eleven_half_ge_787_of_gt_647 hMem (by omega)
  omega

#print axioms core45_eleven_ge_1574_at_six_large
#print axioms core45_eleven_gt_1294_at_six_large

end OMA.Erdos1052Z11ExcludeSixLargeThrough1294
