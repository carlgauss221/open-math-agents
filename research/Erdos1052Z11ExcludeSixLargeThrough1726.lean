import Erdos1052Z11FarMinimumSeedObstructionThrough1726
import Erdos1052Z11NearFirstSmallBinarySources
import Erdos1052Z11NearCoreSeedShapeThrough1726
import Erdos1052Z11NearOneSeedShapeThrough1726
import Erdos1052Z11NearTwoSeedShapeThrough1726
import Erdos1052Z11SeedSuccessorInjection
import Erdos1052Z11SixLargeElevenGapAfter1726
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeSixLargeThrough1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CountsThrough1726
  (core45_exterior_counts_through_1726 core45_small_seed_count_ge_large_nonseed_count_through_1726)
open OMA.Erdos1052Z11FarMinimumSeedObstructionThrough1726 (core45_exactly_two_large_nonseeds_through_1726)
open OMA.Erdos1052Z11BinaryCasesByLargeNonseedCount1726
  (core45_binary_cases_by_large_nonseed_count_through_1726 threeNonseedBinaryHalvesThrough1726)
open OMA.Erdos1052Z11BinaryCasesThrough1726 (core45_binary_half_mem_through_1726_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenCasesThrough1726 (core45_eleven_cases_through_1726_at_six_large)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1726
  (near_prefix_prime_not_dvd_eleven_through_1726 near_prefix_prime_not_dvd_binary_through_1726)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1726
  (far_prefix_prime_not_dvd_eleven_through_1726 far_prefix_prime_not_dvd_binary_through_1726)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes
  (small_binary_successor_shape_for_cover_of_factors far_small_binary_successor_shape_of_factors)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarCoreSeedShapeThrough1726 (far_core_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11FarOneSeedShapeThrough1726 (far_one_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11FarTwoSeedShapeThrough1726 (far_two_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11NearCoreSeedShapeThrough1726 (near_core_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (near_one_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11NearTwoSeedShapeThrough1726 (near_two_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1726 (farSeedIndicesThrough1726)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11SeedSuccessorInjection (seed_tail_count_le_complement)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenGapAfter1726 (six_large_eleven_half_ge_953_of_gt_863)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private binary_half_facts eleven_half_facts from Erdos1052Z11FarMinimumSeedObstructionThrough1726
open private close_mem_exterior from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 19000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1800

private theorem seed_divisor_order {m e x : ℕ} (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hxPrime : x.Prime) (hxLo : 122 < x)
    (hs : m / 2 ∈ threeNonseedBinaryHalvesThrough1726)
    (heCases : e = 1574 ∨ e = 1646 ∨ e = 1658)
    (hxSeed : x ∣ (2 ^ m + 1) / 5 ∨ x ∣ (1 + 11 ^ e) / 122) :
    ∃ a t : ℕ, (a, t) ∈ farSeedIndicesThrough1726 ∧
      4 * t ∣ x - 1 ∧ x ∣ a ^ (2 * t) + 1 := by
  rcases hxSeed with hxX | hxY
  · obtain ⟨hIdx, hPrime, hOdd⟩ := binary_half_facts hs
    have hmEq : 2 * (m / 2) = m := by omega
    have hRaw : x ∣ 2 ^ (2 * (m / 2)) + 1 :=
      hmEq.symm ▸ (binary_normalized_dvd_iff hm4 hxPrime (by omega)).1 hxX
    exact ⟨2, m / 2, hIdx, four_mul_index_dvd_prime_sub_one_of_binary_seed
      hxPrime (by omega) hPrime hOdd hRaw, hRaw⟩
  · have ht : e / 2 = 787 ∨ e / 2 = 823 ∨ e / 2 = 829 := by omega
    obtain ⟨hIdx, hPrime, hOdd⟩ := eleven_half_facts ht
    have heEq : 2 * (e / 2) = e := by omega
    have hRaw : x ∣ 1 + 11 ^ (2 * (e / 2)) :=
      heEq.symm ▸ (eleven_normalized_dvd_iff he4 hxPrime hxLo).1 hxY
    exact ⟨11, e / 2, hIdx, four_mul_index_dvd_prime_sub_one_of_eleven_seed
      hxPrime (by omega) hPrime hOdd hRaw, by simpa only [Nat.add_comm] using hRaw⟩

private theorem small_prime_lt_cut {x : ℕ} (hx : x.Prime) (hxTwo : x ≠ 2)
    (hLe : x ≤ 10 ^ 45) : x < 10 ^ 45 := by
  have hxOdd := Nat.odd_iff.mp (hx.odd_of_ne_two hxTwo)
  have hEven : ((10 : ℕ) ^ 45) % 2 = 0 := by decide +kernel
  omega

private theorem mul_le_cut_of_successor {x j M : ℕ} (hxHi : x + 1 ≤ 10 ^ 45)
    (hEq : x + 1 = 2 * 11 ^ j * M) : 2 * M ≤ 10 ^ 45 := calc
  _ ≤ (2 * 11 ^ j) * M :=
    Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide)))
  _ = x + 1 := hEq.symm
  _ ≤ _ := hxHi

/-- Seed primes and their distinct suppliers occupy separate places outside the prefix. -/
theorem small_seed_count_le_remaining_places {P C U : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP11 : 11 ∉ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (h122 : 122 ∣ 1 + 11 ^ e) :
    let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
    let R := S \ U
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) →
    (∀ x ∈ R, (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ U) →
      (x ∣ X ∨ x ∣ Y) → False) →
    2 * (S.filter (fun p => p ∣ X ∨ p ∣ Y)).card ≤ R.card := by
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  let R := S \ U
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := R.filter (fun p => p ∣ X ∨ p ∣ Y)
  dsimp only
  intro hUNo hObstruction
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
  have hKCard : (S.filter (fun p => p ∣ X ∨ p ∣ Y)).card ≤ K.card := Finset.card_le_card (by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    have hpU : p ∉ U := fun hpU => hpSeed.elim (hUNo p hpU).1 (hUNo p hpU).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpS, hpU⟩, hpSeed⟩)
  have hClosure := (facts hP (supported_eleven (e := e)) E).1
  have hSuppliers (x : ℕ) (hx : x ∈ K) : ∃ r ∈ R, r ∣ x + 1 := by
    obtain ⟨hxR, hxSeed⟩ := Finset.mem_filter.mp hx
    have hxCut : x ≤ 10 ^ 45 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR).1).2
    obtain ⟨hxPrime, hxTwo⟩ := hP x (hRP x hxR)
    have hxSucc := Nat.succ_le_of_lt (small_prime_lt_cut hxPrime hxTwo hxCut)
    have hNeed : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 ∧ r ∉ C ∪ U := by
      by_contra! hNone
      exact hObstruction x hxR hNone hxSeed
    obtain ⟨r, hrPrime, hrTwo, hrEleven, hrDvd, hrOut⟩ := hNeed
    have hrP := hClosure r hrPrime hrTwo (by simpa using hrEleven) x (hRP x hxR) hrDvd
    have hrSize : r ≤ 10 ^ 45 := (Nat.le_of_dvd (Nat.succ_pos x) hrDvd).trans hxSucc
    have hrSC : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hrP, fun hrC => hrOut (Finset.mem_union_left _ hrC)⟩, hrSize⟩
    exact ⟨r, Finset.mem_sdiff.mpr ⟨hrSC, fun hrU => hrOut (Finset.mem_union_right _ hrU)⟩, hrDvd⟩
  have hTwice : 2 * K.card ≤ R.card :=
    seed_tail_count_le_complement hP E (fun p hp => hRP p hp)
      (fun h => hP11 (hRP 11 h)) h5 h122 hSuppliers
  exact (Nat.mul_le_mul_left 2 hKCard).trans hTwice

/-- A small seed prime must obtain a previously unused exterior factor in
its successor. Two seed primes would therefore occupy at least four places. -/
private theorem no_room_for_small_seed_suppliers {P C U : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP11 : 11 ∉ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (h122 : 122 ∣ 1 + 11 ^ e) :
    let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
    let R := S \ U
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) →
    2 ≤ (S.filter (fun p => p ∣ X ∨ p ∣ Y)).card → R.card ≤ 3 →
    (∀ x ∈ R, (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ U) →
      (x ∣ X ∨ x ∣ Y) → False) → False := by
  dsimp only
  intro hUNo hSeedCard hRCard hObstruction
  have hPlaces := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo hObstruction
  omega

/-- No solution in the two 45-prime cores has eleven exponent at most 1726
with at most eighteen exteriors and at most six above (10^{45}). -/
theorem core45_eleven_gt_1726_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 1726 < n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → 1726 < e
  intro hCount hG
  by_contra! heHi
  have hmEq : 2 * (m / 2) = m := by change m % 4 = 2 at hm4; omega
  have heCases : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
    core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hsBig := core45_binary_half_mem_through_1726_at_six_large
    h hS hm4 he4 hb hCore heHi hCount hG
  have hTwo : N.card = 2 :=
    core45_exactly_two_large_nonseeds_through_1726 h hS hm4 he4 hb hCore heHi hCount hG
  have hs : m / 2 ∈ threeNonseedBinaryHalvesThrough1726 := by
    rcases (core45_binary_cases_by_large_nonseed_count_through_1726
      h hS hm4 he4 hb hCore heHi hCount hG).1 with hSmall | hThree
    · have hSCase : m / 2 = 2557 ∨ m / 2 = 2657 ∨ m / 2 = 2659 := hSmall.2
      rcases hSCase with hEq | hEq | hEq <;> rw [hEq] <;> decide +kernel
    · exact hThree.2
  have hAtLeast : 2 ≤ K.card := hTwo.ge.trans
    (core45_small_seed_count_ge_large_nonseed_count_through_1726
      h hS hm4 he4 hb hCore heHi hCount hG)
  have hSCard : S.card = 12 :=
    (core45_exterior_counts_through_1726 h hS hm4 he4 hb hCore heHi hCount hG).2.1
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rcases heCases with hEq | hEq | hEq <;> rw [hEq] <;> decide +kernel
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hP11 : 11 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 11)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (hP p (Finset.mem_sdiff.mp (hST hp)).1).1
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcDvd⟩ := hClose
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
    change U ⊆ S at hUS
    have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, near_prefix_prime_not_dvd_eleven_through_1726 (hCat p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact near_prefix_prime_not_dvd_binary_through_1726 (hCat p hp) hsBig (hPrime p (hUS hp))
    have hRCard : (S \ U).card ≤ 3 := by
      rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
      decide
    apply no_room_for_small_seed_suppliers hP hP11 E h5 h122 hUNo hAtLeast hRCard
    intro x hx hFactors hxSeed
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hxU := (Finset.mem_sdiff.mp hx).2
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hST hxS)
    have hxNe : x ≠ c := by
      intro hxEq
      subst x
      rcases hxSeed with hxX | hxY
      · apply near_prefix_prime_not_dvd_binary_through_1726 (Or.inl hc) hsBig (hPrime c hxS)
        exact hmEq.symm ▸ hxX
      · exact near_prefix_prime_not_dvd_eleven_through_1726 (Or.inl hc) heCases hxY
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
        (fun hxV => hxU (Finset.mem_of_mem_erase hxV))⟩
    obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, hpList, _, _, _, _,
      _, _, _, _, _, _, _, hpMin, _⟩ :=
      core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcDvd hCount
    have hFloor (q : ℕ) (hq : q ∈ P \ D) : 58922351164924629223 ≤ q :=
      (near_first_candidate_floor (p := p) hb hc hpList).trans (hpMin q hq)
    have hVCat (q : ℕ) (hq : q ∈ V) : q ∈ nearNinePrimeList := by
      refine (hCat q (Finset.mem_of_mem_erase hq)).resolve_left fun hqClose => ?_
      have hQSmall : q < 58922351164924629223 := by
        fin_cases hqClose <;> decide +kernel
      exact hQSmall.not_ge (hFloor q (hV q hq))
    have hxFloor := hFloor x hxD
    have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
    have hxSucc := Nat.succ_le_of_lt hxHi
    obtain ⟨a, t, hIdx, hxOrder, hxRaw⟩ :=
      seed_divisor_order hm4 he4 (hP x hxP).1 (by omega) hs heCases hxSeed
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
      exact near_core_seed_shape_not_dvd_through_1726 hb hc hIdx hF hCard hj hxFloor hxHi
        hxOrder (by omega) hxRaw
    · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact near_one_seed_shape_not_dvd_through_1726 hb hc hIdx (hVCat d hd)
        hF hCard hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact near_two_seed_shape_not_dvd_through_1726 hIdx (hVCat d hd) (hVCat f hf) hNe hj
        (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    change U ⊆ S at hUS
    have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, far_prefix_prime_not_dvd_eleven_through_1726 (hCat p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact far_prefix_prime_not_dvd_binary_through_1726 (hCat p hp) hsBig (hPrime p (hUS hp))
    have hRCard : (S \ U).card ≤ 3 := by
      rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
    apply no_room_for_small_seed_suppliers hP hP11 E h5 h122 hUNo hAtLeast hRCard
    intro x hx hFactors hxSeed
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hxT := hST hxS
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    have hxOut : x ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr ⟨hxP, fun hxIn =>
      (Finset.mem_union.mp hxIn).elim hxC (Finset.mem_sdiff.mp hx).2⟩
    have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
    have hxFloor := hFloor x hxT
    have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
    have hxSucc := Nat.succ_le_of_lt hxHi
    obtain ⟨a, t, hIdx, hxOrder, hxRaw⟩ :=
      seed_divisor_order hm4 he4 (hP x hxP).1 (by omega) hs heCases hxSeed
    have hFour := (dvd_mul_right 4 t).trans hxOrder
    rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP
        (hUS.trans hST) (fun p hp => hFloor p (hST (hUS hp))) hxOut hFactors hxSucc hFour with
        hOnly | hOne | hPair
    · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
      have hM := far_small_binary_core_multiplier_mem hb hF hCard (mul_le_cut_of_successor hxSucc hEq)
      exact far_core_seed_shape_not_dvd_through_1726 hb hIdx hM hj hxFloor hxHi hxOrder (by omega) hxRaw
    · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact far_one_seed_shape_not_dvd_through_1726 hIdx (hCat d hd) (far_two_free_multiplier_mem hb hF hCard)
        hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact far_two_seed_shape_not_dvd_through_1726 hIdx (hCat d hd) (hCat f hf) hNe hj
        (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw

/-- After excluding the window, the next possible eleven half-index is 953. -/
theorem core45_eleven_ge_1906_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 1906 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  have he := core45_eleven_gt_1726_at_six_large h hS hm4 he4 hb hCore hCount hG
  have ht := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hLo := six_large_eleven_half_ge_953_of_gt_863 ht (by omega)
  omega

#print axioms small_seed_count_le_remaining_places
#print axioms core45_eleven_gt_1726_at_six_large
#print axioms core45_eleven_ge_1906_at_six_large

end OMA.Erdos1052Z11ExcludeSixLargeThrough1726
