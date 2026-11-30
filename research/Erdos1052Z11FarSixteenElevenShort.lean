import Erdos1052Z11FarSixteenExplicitBound
import Erdos1052Z11FarNineBinaryPrefixProduct
import Erdos1052Z11FarFourteenCompositeTenthBound
import Erdos1052Z11FarTailFourLarge
import Erdos1052Z11ElevenSquareSeedBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenElevenShort

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11FarSixteenRelativeSeedBound (core45_far_sixteen_relative_seed_bound)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11LargeNonseedAtSixteen
  (core45_large_nonseed_of_small_nine_prefix nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11FarFourHugeExteriors (core45_far_four_large_of_three_blocks_and_nonseed)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11Core45SeedSmallOrders (sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11FarNineBinaryPrefixProduct (core45_far_nine_prefix_with_binary_product_of_short_tail_cap)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_eleventh_bound_of_short_tail_caps)
open OMA.Erdos1052Z11FarTailFourLarge (far_short_tail_cap_from_four_large far_eleventh_tail_cap_from_four_large)
open OMA.Erdos1052Z11ReducedPrefixTailIteration (no_abundance_balance_with_marked_tail)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight binary_weight_le_of_bound
  from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 16000

/-- Two Sophie Germain factors and the eleven quotient give three large
primes when their size bounds clear the prefix and four potential factors. -/
theorem core45_far_four_large_of_raw_seed_floors {n b r K : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    let M := (∏ p ∈ U, p) * K ^ 4
    T.card ≤ 16 → U ⊆ T → U.card = 9 → r ∈ T \ U →
    K < r → (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) → 1 ≤ K →
    5 * M < 2 ^ (m / 2 - 1) → 122 * M < 1 + 11 ^ e →
    ∃ H ⊆ T \ U, H.card = 4 ∧ ∀ p ∈ H, K ≤ p := by
  dsimp only
  intro hCount hU hUCard hr hrBig hrNoX hrNoY hK hBin hEleven
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let M := (∏ p ∈ U, p) * K ^ 4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨a, d, hProd, haLo, hdLo, _, _, _, _⟩ := normalized_sophie_binary_blocks hsOdd hsLo
  rw [hmEq] at hProd
  let A : List ℕ := [a, d]
  let Y := (1 + 11 ^ e) / 122
  let B : List ℕ := [Y]
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by simpa [A] using hProd.symm
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hYMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYBig : M < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    rw [hYMul]
    exact hEleven
  have hASize (x : ℕ) (hx : x ∈ A) : M < x := by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Nat.lt_of_mul_lt_mul_left (hBin.trans_le haLo)
    · exact Nat.lt_of_mul_lt_mul_left (hBin.trans_le hdLo)
  have hBSize (x : ℕ) (hx : x ∈ B) : M < x := by
    simp only [B, List.mem_singleton] at hx
    exact hx ▸ hYBig
  exact core45_far_four_large_of_three_blocks_and_nonseed h hS hm4 he4 hb hCore hCount hU hUCard
    hr hrBig hrNoX hrNoY hK hAProd (by simp [B, Y, e]) hASize hBSize (by rfl)

/-- Distinctness absorbs the four large factors in the eleventh-prime
certificate even when the seed supplies only three large blocks. -/
theorem core45_far_eleven_prefix_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 16 →
    ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304 ∧
      ∃ H ⊆ T \ U, H.card = 4 ∧ ∀ p ∈ H, 10 ^ 122 ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hH4 {U : Finset ℕ} {K : ℕ} (hU : U ⊆ T) (hUCard : U.card = 9)
      (hUSmall : ∀ p ∈ U, p < 180000000000000000000000000000)
      (hPowers : (∏ p ∈ U, p) * K ^ 4 ≤ 10 ^ 751)
      (hK : 1 ≤ K) (hKPow : K + 1 < (2 : ℕ) ^ 537) :
      ∃ H ⊆ T \ U, H.card = 4 ∧ ∀ p ∈ H, K ≤ p := by
    obtain ⟨r, hr, hrWeight, hrNoX, hrNoY⟩ :=
      core45_large_nonseed_of_small_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard hUSmall
    have hrBig := lower_of_two_pow_dvd hKPow (two_pow_dvd_of_binary_weight hrWeight)
    refine core45_far_four_large_of_raw_seed_floors h hS hm4 he4 hb hCore hCount hU hUCard
      hr hrBig hrNoX hrNoY hK ?_ ?_
    · exact (Nat.mul_le_mul_left 5 hPowers).trans_lt
        ((by decide +kernel : 5 * 10 ^ 751 < (2 : ℕ) ^ 2502).trans_le
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    · exact (Nat.mul_le_mul_left 122 hPowers).trans_lt
        ((by decide +kernel : 122 * 10 ^ 751 < (11 : ℕ) ^ 838).trans_le
          ((Nat.pow_le_pow_right (by decide) heLo).trans (Nat.le_add_left _ _)))
  obtain ⟨V, hV, hVCard, hVSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  obtain ⟨H₀, hH₀, hH₀Card, hH₀Big⟩ := hH4 (K := 10 ^ 62) hV hVCard hVSmall
    ((Nat.mul_le_mul_right _ (nine_short_primes_product_le hVCard hVSmall)).trans (by decide +kernel))
    (by decide) (by decide +kernel)
  have hTail₀ := far_short_tail_cap_from_four_large hCP hCount
    (hH₀.trans Finset.sdiff_subset) hH₀Card hH₀Big
  obtain ⟨V', hV', hV'Card, hV'Small, _, hV'Prod, _⟩ :=
    core45_far_nine_prefix_with_binary_product_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent hTail₀
  obtain ⟨H, hH, hHCard, hHBig⟩ := hH4 (K := 10 ^ 122) hV' hV'Card
    (fun p hp => (hV'Small p hp).trans (by decide))
    ((Nat.mul_le_mul_right _ hV'Prod).trans (by decide +kernel)) (by decide) (by decide +kernel)
  have hHT : H ⊆ T := hH.trans Finset.sdiff_subset
  have hTail := far_short_tail_cap_from_four_large hCP hCount hHT hHCard
    (fun p hp => (by decide : (10 : ℕ) ^ 62 ≤ 10 ^ 122).trans (hHBig p hp))
  have hCountLo : 11 ≤ T.card :=
    (by decide : 11 ≤ 14).trans ((fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1)
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight, hUProd⟩ :=
    far_eleventh_bound_of_short_tail_caps h hS hm4 he4 hb hCore hAbsent hCountLo hTail
      (fun _ _ _ _ _ _ hDP hDC hSm hFloor =>
        far_eleventh_tail_cap_from_four_large hCP hCount hHT hHCard hHBig hDP hDC hSm hFloor)
  refine ⟨U, hU, hUCard, hUSmall, hUWeight, hUProd, H, ?_, hHCard, hHBig⟩
  exact fun p hp => Finset.mem_sdiff.mpr ⟨hHT hp, fun hpU =>
    (hUSmall p hpU).not_ge ((by decide : (5 : ℕ) * 10 ^ 59 ≤ 10 ^ 122).trans (hHBig p hp))⟩

/-- With the certified eleven-prime prefix, only one unmarked exterior
remains at the high cutoff for the binary valuation. -/
theorem core45_far_sixteen_binary_lt_29850 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 29850 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let K : ℕ := 10 ^ 1004
  change T.card ≤ 16 → m < 29850
  intro hCount
  by_contra! hmBig
  obtain ⟨V, hV, hVCard, hVSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  change V ⊆ T at hV
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hSize : (T \ V).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hV, hVCard]
    exact Nat.sub_le_sub_right hCount 9
  have hVWeight : (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 873 := calc
    _ ≤ ∑ _p ∈ V, (97 : ℕ) := Finset.sum_le_sum fun p hp =>
      binary_weight_le_of_bound (hVSmall p hp) (by decide +kernel)
    _ = 873 := by simp [hVCard]
  obtain ⟨r, hr, hrWeight, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 7) (L := 4016) hP E hm4 he4 hb hCP
      hV hSize hVWeight ((by decide : 379 + 873 + 7 * 4016 < 29850).trans_le hmBig) (by decide)
  have hrBig : K < r := lower_of_two_pow_dvd (by decide +kernel : K + 1 < (2 : ℕ) ^ 4017)
    (two_pow_dvd_of_binary_weight hrWeight)
  have hProd : (∏ p ∈ V, p) * K ^ 4 ≤ 10 ^ 4280 :=
    (Nat.mul_le_mul_right _ (nine_short_primes_product_le hVCard hVSmall)).trans_eq
      (by dsimp only [K]; rw [← pow_mul, ← pow_add])
  obtain ⟨hRel, heRel⟩ := core45_far_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hAbsent hCount
  have hBin : 5 * ((∏ p ∈ V, p) * K ^ 4) < 2 ^ (m / 2 - 1) :=
    (Nat.mul_le_mul_left 5 hProd).trans_lt ((by decide +kernel :
      5 * 10 ^ 4280 < (2 : ℕ) ^ 14225).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have hEleven : 122 * ((∏ p ∈ V, p) * K ^ 4) < 1 + 11 ^ e :=
    (Nat.mul_le_mul_left 122 hProd).trans_lt ((by decide +kernel :
      122 * 10 ^ 4280 < (2 : ℕ) ^ 14225).trans_le
      ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 14225 ≤ m / 2 - 700)).trans hRel))
  obtain ⟨H, hH, hHCard, hHBig⟩ := core45_far_four_large_of_raw_seed_floors h hS hm4 he4 hb hCore
    hCount hV hVCard hr hrBig hrNoX hrNoY (by decide : 1 ≤ K) hBin hEleven
  obtain ⟨U, hU, hUCard, hUSmall, _, hUProd, _, _, _, _⟩ :=
    core45_far_eleven_prefix_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  change U ⊆ T at hU
  have hHT : H ⊆ T := hH.trans Finset.sdiff_subset
  have hHOut : H ⊆ T \ U := fun p hp => Finset.mem_sdiff.mpr ⟨hHT hp, fun hpU =>
    (hUSmall p hpU).not_ge ((by decide : (5 : ℕ) * 10 ^ 59 ≤ K).trans (hHBig p hp))⟩
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTail : (T \ U).card ≤ 5 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 11
  have hOther : ((T \ U) \ H).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hHOut, hHCard]
    exact Nat.sub_le_sub_right hTail 4
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ (502 - 4) :=
    core45_prefix_reduced_den_le hb hDisjoint
      (fun p hp => (hP p (Finset.mem_sdiff.mp (hU hp)).1).1.pos) hUProd
  have hmFloor : K ≤ 2 ^ m := calc
    _ ≤ ((2 : ℕ) ^ 4) ^ 1004 := Nat.pow_le_pow_left (by decide : 10 ≤ (2 : ℕ) ^ 4) _
    _ = 2 ^ (4 * 1004) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have heFloor : K ≤ 11 ^ e := calc
    _ ≤ (11 : ℕ) ^ 1004 := Nat.pow_le_pow_left (by decide : 10 ≤ (11 : ℕ)) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact no_abundance_balance_with_marked_tail (a := 502) (k := 1) (fun p hp => (hP p hp).1.pos)
    hDP (hAfter.symm ▸ hHOut) (hAfter.symm ▸ hTail.trans (by decide : 5 ≤ 7))
    (hAfter.symm ▸ hOther) (by decide) hDen hHBig hmFloor heFloor (abundance_eq_of_balance hP E)

end OMA.Erdos1052Z11FarSixteenElevenShort
