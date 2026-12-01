import Erdos1052Z11SeedWindowObstruction

namespace OMA.Erdos1052Z11CompositeSeedWindowObstruction

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedShapeObstructionsAt2894
  (FarSeedShapeChecks NearSeedShapeChecks core45_far_seed_shape_obstruction core45_near_seed_shape_obstruction)
open OMA.Erdos1052Z11SmallSeedCountsAt2894 (core45_small_seed_support_bounds_of_seed_blocks_if)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11SixLargePrimeElevenHalf (core45_eleven_half_prime_at_six_large)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11AtLeastTwoLargeNonseeds (core45_two_or_three_large_nonseeds_at_six_large)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private no_room_for_small_seed_suppliers small_prime_lt_cut from Erdos1052Z11ExcludeSixLargeThrough1726

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- Compositeness, prefix nondivisibility, and successor shape checks for
the two seed exponents. -/
structure CompositeSeedWindowChecks (s t : ℕ) : Prop where
  binaryBlocks : ∃ A D : ℕ, A * D = (2 ^ (2 * s) + 1) / 5 ∧
    1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime
  elevenComposite : let Y := (1 + 11 ^ (2 * t)) / 122
    1 < Y ∧ ¬ Y.Prime
  farBinaryPrefix : ∀ p ∈ farNinePrimeList, p.Prime → ¬ p ∣ (2 ^ (2 * s) + 1) / 5
  nearBinaryPrefix : ∀ p, (p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    p.Prime → ¬ p ∣ (2 ^ (2 * s) + 1) / 5
  farElevenPrefix : ∀ p ∈ farNinePrimeList, p.Prime → ¬ p ∣ (1 + 11 ^ (2 * t)) / 122
  nearElevenPrefix : ∀ p, (p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    p.Prime → ¬ p ∣ (1 + 11 ^ (2 * t)) / 122
  farBinaryShapes : FarSeedShapeChecks 2 s
  farElevenShapes : FarSeedShapeChecks 11 t
  nearElevenShapes : NearSeedShapeChecks 11 t

/-- The far profile needs too many small exterior places. In the near
profile, the small seed divisors fill all the places after the prefix. -/
theorem core45_false_of_composite_seed_window_checks {n b s t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : padicValNat 2 n = 2 * s) (he : n.factorization 11 = 2 * t)
    (hData : CompositeSeedWindowChecks s t) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 18 → G.card ≤ 6 → E.card = 1 → False := by
  intro P T G E hCount hG hE
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  have heEq : e = 2 * t := he
  have hmEq : 2 * s = m := hm.symm
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hsEq : m / 2 = s := by omega
  have htEq : e / 2 = t := by omega
  have hsPrime : s.Prime := hsEq ▸ core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsOdd : Odd s := Nat.odd_iff.mpr (by omega)
  have htPrime : t.Prime := htEq ▸ core45_eleven_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htOdd : Odd t := Nat.odd_iff.mpr (by omega)
  have hBlocks : ∃ A D : ℕ, A * D = X ∧ 1 < A ∧ 1 < D ∧
      (¬ A.Prime ∨ ¬ D.Prime) ∧ (True → ¬ A.Prime ∧ ¬ D.Prime) := by
    obtain ⟨A, D, hEq, hA, hD, hAComposite, hDComposite⟩ := hData.binaryBlocks
    refine ⟨A, D, ?_, hA, hD, Or.inl hAComposite, fun _ => ⟨hAComposite, hDComposite⟩⟩
    dsimp only [X]
    rwa [← hmEq]
  have hYComposite : 1 < Y ∧ ¬ Y.Prime := by
    dsimp only [Y]
    rw [heEq]
    exact hData.elevenComposite
  obtain ⟨_, hKFull, hElevenSmall⟩ := core45_small_seed_support_bounds_of_seed_blocks_if
    h hS hm4 he4 hb hCore hBlocks hYComposite hCount hG
  have hKN : N.card ≤ K.card := hKFull trivial
  have hNLo : 2 ≤ N.card :=
    (core45_two_or_three_large_nonseeds_at_six_large h hS hm4 he4 hb hCore hCount hG).1
  have hK2 : 2 ≤ K.card := hNLo.trans hKN
  have hSmall : S.card ≤ 12 := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw {x : ℕ} (hx : x ∣ Y) : x ∣ 11 ^ (2 * t) + 1 := by
    rw [Nat.add_comm, ← heEq]
    exact hx.trans (Nat.div_dvd_of_dvd h122)
  have hXRaw {x : ℕ} (hx : x ∣ X) : x ∣ 2 ^ (2 * s) + 1 := by
    rw [hmEq]
    exact hx.trans (Nat.div_dvd_of_dvd h5)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hP11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 11)
  have hSP (p : ℕ) (hp : p ∈ S) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (hP p (hSP p hp)).1
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcDvd⟩ := hClose
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
    change U ⊆ S at hUS
    have hNearNo (x : ℕ) (hxP : x.Prime) (hxCat : x ∈ closePrimes ∨ x ∈ nearNinePrimeList) :
        (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
      refine ⟨?_, ?_⟩
      · dsimp only [X]
        rw [← hmEq]
        exact hData.nearBinaryPrefix x hxCat hxP
      · dsimp only [Y]
        rw [heEq]
        exact hData.nearElevenPrefix x hxCat hxP
    have hUNo (x : ℕ) (hx : x ∈ U) := hNearNo x (hPrime x (hUS hx)) (hCat x hx)
    have hKSub : K ⊆ S \ U := by
      intro p hp
      obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hUNo p hpU).1 (hUNo p hpU).2⟩
    have hRCard : (S \ U).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hUS, hUCard]; omega
    have hSaturated : S \ U ⊆ K :=
      (Finset.eq_of_subset_of_card_le hKSub (hRCard.trans hK2)).ge
    obtain ⟨y, hyS, hyY⟩ := hElevenSmall hE
    change y ∈ S at hyS
    change y ∣ Y at hyY
    have hyR : y ∈ S \ U := hKSub (Finset.mem_filter.mpr ⟨hyS, Or.inr hyY⟩)
    have hyNe : y ≠ c := by
      intro hEq
      subst y
      exact (hNearNo c (hPrime c hyS) (Or.inl hc)).2 hyY
    obtain ⟨hClosure, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
    have hyP := hSP y hyS
    have hyCut := small_prime_lt_cut (hPrime y hyS) (hP y hyP).2 (Finset.mem_filter.mp hyS).2
    have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ y + 1 → r ∈ C ∪ U := by
      intro r hrPrime hrTwo hrEleven hrDvd
      by_contra hrOut
      have hrP := hClosure r hrPrime hrTwo (by simpa using hrEleven) y hyP hrDvd
      have hrCut := (Nat.le_of_dvd (Nat.succ_pos y) hrDvd).trans (Nat.succ_le_of_lt hyCut)
      have hrT : r ∈ T := Finset.mem_sdiff.mpr ⟨hrP, fun hrC => hrOut (Finset.mem_union_left U hrC)⟩
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrT, hrCut⟩
      have hrR : r ∈ S \ U :=
        Finset.mem_sdiff.mpr ⟨hrS, fun hrU => hrOut (Finset.mem_union_right C hrU)⟩
      rcases (Finset.mem_filter.mp (hSaturated hrR)).2 with hrX | hrY
      · exact hNoB r hrPrime hrTwo (by simpa using hrEleven)
          (hrX.trans (Nat.div_dvd_of_dvd h5)) y hyP hrDvd
      · exact hNoE r hrPrime hrTwo (by simpa using hrEleven)
          (hrY.trans (Nat.div_dvd_of_dvd h122)) y hyP hrDvd
    exact core45_near_seed_shape_obstruction h hS hm4 he4 hb hCore hc hcDvd hyNe hData.nearElevenShapes
      (Or.inr rfl) htPrime htOdd (hYRaw hyY) hCount hUS hCat hyR hFactors
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcDvd => hClose ⟨c, hc, hcDvd⟩
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    change U ⊆ S at hUS
    have hUNo (x : ℕ) (hx : x ∈ U) : (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
      refine ⟨?_, ?_⟩
      · dsimp only [X]
        rw [← hmEq]
        exact hData.farBinaryPrefix x (hCat x hx) (hPrime x (hUS hx))
      · dsimp only [Y]
        rw [heEq]
        exact hData.farElevenPrefix x (hCat x hx) (hPrime x (hUS hx))
    have hRCard : (S \ U).card ≤ 3 := by rw [Finset.card_sdiff_of_subset hUS, hUCard]; omega
    refine no_room_for_small_seed_suppliers (C := C) hP hP11 hBalance h5 h122 hUNo hK2 hRCard ?_
    intro x hx hFactors hxSeed
    rcases hxSeed with hxX | hxY
    · exact core45_far_seed_shape_obstruction h hS hm4 he4 hb hCore hAbsent hData.farBinaryShapes
        (Or.inl rfl) hsPrime hsOdd (hXRaw hxX) hUS hCat hx hFactors
    · exact core45_far_seed_shape_obstruction h hS hm4 he4 hb hCore hAbsent hData.farElevenShapes
        (Or.inr rfl) htPrime htOdd (hYRaw hxY) hUS hCat hx hFactors

#print axioms core45_false_of_composite_seed_window_checks

end OMA.Erdos1052Z11CompositeSeedWindowObstruction
