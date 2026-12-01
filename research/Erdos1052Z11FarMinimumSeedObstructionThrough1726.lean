import Erdos1052Z11BinaryCasesByLargeNonseedCount1726
import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11FarCoreSeedShapeThrough1726
import Erdos1052Z11FarOneSeedShapeThrough1726
import Erdos1052Z11FarTwoSeedShapeThrough1726
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11FarMinimumSeedObstructionThrough1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11CountsThrough1726 (core45_exterior_counts_through_1726)
open OMA.Erdos1052Z11BinaryCasesByLargeNonseedCount1726
  (threeNonseedBinaryHalvesThrough1726 core45_binary_cases_by_large_nonseed_count_through_1726)
open OMA.Erdos1052Z11BinaryCasesThrough1726 (binary_half_prime_odd_through_1726)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11SixLargeElevenCasesThrough1726 (core45_eleven_cases_through_1726_at_six_large)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (far_small_binary_successor_shape)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1726 (farSeedIndicesThrough1726)
open OMA.Erdos1052Z11FarCoreSeedShapeThrough1726 (far_core_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11FarOneSeedShapeThrough1726 (far_one_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11FarTwoSeedShapeThrough1726 (far_two_seed_shape_not_dvd_through_1726)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem binary_half_facts {s : ℕ} (hs : s ∈ threeNonseedBinaryHalvesThrough1726) :
    (2, s) ∈ farSeedIndicesThrough1726 ∧ s.Prime ∧ Odd s := by
  have hCheck : (threeNonseedBinaryHalvesThrough1726.all fun s =>
      decide ((2, s) ∈ farSeedIndicesThrough1726 ∧ s ∈ binaryHalvesThrough1726)) = true := by
    decide +kernel
  obtain ⟨hPair, hCatalog⟩ := of_decide_eq_true (List.all_eq_true.mp hCheck s hs)
  exact ⟨hPair, binary_half_prime_odd_through_1726 hCatalog⟩

private theorem eleven_half_facts {t : ℕ} (ht : t = 787 ∨ t = 823 ∨ t = 829) :
    (11, t) ∈ farSeedIndicesThrough1726 ∧ t.Prime ∧ Odd t := by
  rcases ht with rfl | rfl | rfl
  all_goals exact ⟨by decide +kernel, by norm_num, by decide +kernel⟩

/-- The least exterior outside any nine small catalog primes avoids both
normalized seeds in the far profiles through eleven exponent 1726. -/
theorem core45_far_small_minimum_avoids_seeds_through_1726 {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 18 → G.card ≤ 6 → (∀ c ∈ closePrimes, ¬ c ∣ n) →
      U ⊆ S → U.card = 9 → (∀ p ∈ U, p ∈ farNinePrimeList) →
        ∃ x ∈ S \ U, (∀ p ∈ T \ U, x ≤ p) ∧ (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 → (∀ c ∈ closePrimes, ¬ c ∣ n) →
    U ⊆ S → U.card = 9 → (∀ p ∈ U, p ∈ farNinePrimeList) →
      ∃ x ∈ S \ U, (∀ p ∈ T \ U, x ≤ p) ∧ (¬ x ∣ X) ∧ (¬ x ∣ Y)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  intro hCount hG hAbsent hUS hUCard hUCatalog
  have hSmallCard : S.card = 12 :=
    (core45_exterior_counts_through_1726 h hS hm4 he4 hb hCore heHi hCount hG).2.1
  have hSmallRest : (S \ U).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hUS, hSmallCard, hUCard]
    decide)
  let x := (S \ U).min' hSmallRest
  have hxS : x ∈ S \ U := Finset.min'_mem _ _
  have hxT := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxS).1).1
  have hxLe := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxS).1).2
  have hxTail : x ∈ T \ U := Finset.mem_sdiff.mpr ⟨hxT, (Finset.mem_sdiff.mp hxS).2⟩
  have hxLeast (p : ℕ) (hp : p ∈ T \ U) : x ≤ p := by
    by_cases hSmall : p ≤ 10 ^ 45
    · obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hp
      exact Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hSmall⟩, hpU⟩)
    · exact hxLe.trans (Nat.le_of_lt (Nat.lt_of_not_ge hSmall))
  have hRest : T \ U = P \ (C ∪ U) := by
    ext p
    simp only [T, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  have hxOut : x ∈ P \ (C ∪ U) := hRest ▸ hxTail
  have hxMin (p : ℕ) (hp : p ∈ P \ (C ∪ U)) : x ≤ p := hxLeast p (hRest.symm ▸ hp)
  have hUT : U ⊆ T := hUS.trans (Finset.filter_subset _ _)
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxPrime, hxTwo⟩ := hP x (Finset.mem_sdiff.mp hxOut).1
  have hxMod := Nat.odd_iff.mp (hxPrime.odd_of_ne_two hxTwo)
  have hxHi : x < 10 ^ 45 := by
    have hEven : (10 ^ 45 : ℕ) % 2 = 0 := by decide +kernel
    omega
  have hxSucc : x + 1 ≤ 10 ^ 45 := Nat.succ_le_of_lt hxHi
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hxFloor : 58922351164924629223 ≤ x := hFloor x hxT
  have hUFloor : ∀ p ∈ U, 58922351164924629223 ≤ p := fun p hp => hFloor p (hUT hp)
  have hNoSeed : ¬ (x ∣ X ∨ x ∣ Y) := by
    intro hxSeed
    have hxOrder : ∃ a t : ℕ, (a, t) ∈ farSeedIndicesThrough1726 ∧
        4 * t ∣ x - 1 ∧ x ∣ a ^ (2 * t) + 1 := by
      rcases hxSeed with hxX | hxY
      · let s := m / 2
        have hs : s ∈ threeNonseedBinaryHalvesThrough1726 := by
          rcases (core45_binary_cases_by_large_nonseed_count_through_1726
            h hS hm4 he4 hb hCore heHi hCount hG).1 with hTwo | hThree
          · have hCases : s = 2557 ∨ s = 2657 ∨ s = 2659 := hTwo.2
            rcases hCases with hs | hs | hs <;> rw [hs] <;> decide +kernel
          · exact hThree.2
        obtain ⟨hsMem, hsPrime, hsOdd⟩ := binary_half_facts hs
        have hmEq : 2 * s = m := by dsimp only [s]; omega
        have hxRaw : x ∣ 2 ^ (2 * s) + 1 := hmEq.symm ▸
          (binary_normalized_dvd_iff hm4 hxPrime (by omega)).1 hxX
        exact ⟨2, s, hsMem, four_mul_index_dvd_prime_sub_one_of_binary_seed
          hxPrime (by omega) hsPrime hsOdd hxRaw, hxRaw⟩
      · let t := e / 2
        have he : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
          core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
        have ht : t = 787 ∨ t = 823 ∨ t = 829 := by dsimp only [t]; omega
        obtain ⟨htMem, htPrime, htOdd⟩ := eleven_half_facts ht
        have heEq : 2 * t = e := by dsimp only [t]; omega
        have hxRaw : x ∣ 1 + 11 ^ (2 * t) := heEq.symm ▸
          (eleven_normalized_dvd_iff he4 hxPrime (by omega)).1 hxY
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
        hUT hUFloor hxOut hxMin hxSucc hFour with hOnly | hOne | hTwo
    · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
      have hM := far_small_binary_core_multiplier_mem hb hF hCard (hBound _ _ hEq)
      have hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1 := by omega
      exact far_core_seed_shape_not_dvd_through_1726 hb hIdx hM hj hxFloor hxHi hxOrd hxEq hxDvd
    · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
      let M := ∏ f ∈ F, f
      have hM := far_two_free_multiplier_mem hb hF hCard
      have hShape : x + 1 = (2 * 11 ^ j) * (d * M) := by
        rw [hEq]
        simp only [M, Nat.mul_assoc]
      have hxEq : x = 2 * 11 ^ j * (d * M) - 1 := by omega
      exact far_one_seed_shape_not_dvd_through_1726 hIdx (hUCatalog d hd) hM hj
        (hBound _ _ hShape) hxFloor hxHi hxOrd hxEq hxDvd
    · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hTwo
      have hShape : x + 1 = (2 * 11 ^ j) * (d * f) := by
        rw [hEq, Nat.mul_assoc]
      have hxEq : x = 2 * 11 ^ j * (d * f) - 1 := by omega
      exact far_two_seed_shape_not_dvd_through_1726 hIdx (hUCatalog d hd) (hUCatalog f hf) hNe hj
        (hBound _ _ hShape) hxFloor hxHi hxOrd hxEq hxDvd
  exact ⟨x, hxS, hxLeast, fun hxX => hNoSeed (Or.inl hxX), fun hxY => hNoSeed (Or.inr hxY)⟩

/-- Through eleven exponent 1726, exactly two large exteriors avoid both seeds. -/
theorem core45_exactly_two_large_nonseeds_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 2
  intro hCount hG
  obtain ⟨_, _, _, hNLo, hNHi, _, hClose, hPrefix⟩ :=
    core45_exterior_counts_through_1726 h hS hm4 he4 hb hCore heHi hCount hG
  change 2 ≤ N.card at hNLo
  change N.card ≤ 3 at hNHi
  by_contra hNotTwo
  have hThree : N.card = 3 := by omega
  have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := by
    intro c hc hcD
    exact hNotTwo (hClose ⟨c, hc, hcD⟩)
  obtain ⟨_, U, hUS, hUCard, hUCatalog, hTailSeed⟩ := hPrefix hThree
  obtain ⟨x, hx, _, hxX, hxY⟩ :=
    core45_far_small_minimum_avoids_seeds_through_1726 h hS hm4 he4 hb hCore heHi
      hCount hG hAbsent hUS hUCard hUCatalog
  exact (hTailSeed x hx).elim hxX hxY

#print axioms core45_far_small_minimum_avoids_seeds_through_1726
#print axioms core45_exactly_two_large_nonseeds_through_1726

end OMA.Erdos1052Z11FarMinimumSeedObstructionThrough1726
