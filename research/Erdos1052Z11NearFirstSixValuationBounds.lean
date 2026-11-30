import Erdos1052Z11NearFirstFiveValuationBounds
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearGroupedSixthSuccessorShapes
import Erdos1052Z11NearGroupedSixthCoreMultipliers
import Erdos1052Z11NearSixthDirectOrderChecks
import Erdos1052Z11NearSixthNestedOrderChecks
import Erdos1052Z11NearSevenSmallBinaryProduct
import Erdos1052Z11FarFirstNineValuationBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFirstSixValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds close_prime_not_dvd_even_seed)
open OMA.Erdos1052Z11NearFiveCandidateSupport
  (nearFirstFourCandidateList near_first_four_candidate_mem near_fifth_candidate_core_or_source)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
  (near_first_candidate_floor near_grouped_sixth_successor_shape)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearFirstFiveValuationBounds
  (core45_near_first_five_valuation_bounds near_first_five_candidates_outside_binary)
open OMA.Erdos1052Z11NearNineBinaryIndexCatalogs
  (nearSingleSophieNineBinaryIndexList near_single_sophie_nine_binary_index_list_eq)
open OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs (nearSingleSophieSevenBinaryIndices)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (nearSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11NearFiveBinaryOrderChecks (near_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11NearSixthDirectOrderChecks
  (near_sixth_core_order_check near_sixth_known_source_order_check)
open OMA.Erdos1052Z11NearSixthNestedOrderChecks (near_sixth_of_fifth_exterior_not_dvd_binary)
open OMA.Erdos1052Z11NearSevenSmallBinaryProduct (core45_near_counts_and_bounds_of_seven_outside_binary)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private two_le_successor_coefficient successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- The close prime and the first six exteriors beyond it lie outside the binary seed. -/
theorem core45_near_six_prefix_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let D := insert c (coreWith2179742219647188991 b)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
        ∃ s ∈ P \ insert r (insert q (insert p D)),
        ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
        ∃ u ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset),
        p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
        r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
        t ∈ nearFifthCandidates b c p q r s ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧
        (∀ x ∈ P \ D, p ≤ x) ∧
        (∀ x ∈ P \ (D ∪ ([p,q,r,s,t] : List ℕ).toFinset), u ≤ x) ∧
        let V := insert c (insert u ([p,q,r,s,t] : List ℕ).toFinset)
        V ⊆ S ∧ V.card = 7 ∧ ∀ x ∈ V, ¬ x ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
      hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin⟩ :=
    core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcD hCount
  let xs : List ℕ := [p,q,r,s,t]
  let U := xs.toFinset
  let L : ℕ := 58922351164924629223
  have hD₁ : D ⊆ insert p D := Finset.subset_insert p D
  have hD₂ := hD₁.trans (Finset.subset_insert q _)
  have hD₃ := hD₂.trans (Finset.subset_insert r _)
  have hD₄ := hD₃.trans (Finset.subset_insert s _)
  have memBaseTail {B : Finset ℕ} {x : ℕ} (hDB : D ⊆ B) (hx : x ∈ P \ B) :
      x ∈ P \ D :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hxD => (Finset.mem_sdiff.mp hx).2 (hDB hxD)⟩
  have hU : U ⊆ P \ D := by
    intro x hx
    simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact memBaseTail hD₁ hq
    · exact memBaseTail hD₂ hr
    · exact memBaseTail hD₃ hs
    · exact memBaseTail hD₄ ht
  have hpLo : L ≤ p := near_first_candidate_floor hb hc hpList
  have hUFloor : ∀ d ∈ U, L ≤ d := by
    intro d hd
    simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have huLo : L ≤ u := by omega
  have htLo : L ≤ t := by omega
  have huP := (Finset.mem_sdiff.mp hu).1
  let k := padicValNat 2 n / 2
  have hk := (core45_near_first_five_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG).1
  have hkList : k ∈ nearSingleSophieNineBinaryIndexList := by
    rw [← near_single_sophie_nine_binary_index_list_eq, List.mem_toFinset] at hk
    exact hk
  have hkEndpoint : k ∈ nearSingleSophieEndpointBinaryIndices := by
    have hIndex := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hIndex.1, hIndex.2.trans (by decide : 3083 ≤ 3389)⟩
  obtain ⟨hkPrime, hkOdd⟩ := near_endpoint_binary_index_prime_of_mem hkEndpoint
  have hmEq : 2 * k = padicValNat 2 n := by dsimp [k]; omega
  have hFourCatalog {d : ℕ} (hd : d ∈ ([p,q,r,s] : List ℕ)) :
      d ∈ nearFirstFourCandidateList b c := by
    obtain ⟨hpFour, hqFour, hrFour, hsFour⟩ :=
      near_first_four_candidate_mem hpList hqList hrList hsList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hpFour
    · exact hqFour
    · exact hrFour
    · exact hsFour
  have huNo : ¬ u ∣ 2 ^ padicValNat 2 n + 1 := by
    intro huDvd
    have huLoFive : 5 < u := by dsimp [L] at huLo; omega
    have huPrime := (hP u huP).1
    have huDvdRaw : u ∣ 2 ^ (2 * k) + 1 := by simpa only [hmEq] using huDvd
    have huOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed huPrime huLoFive
      hkPrime hkOdd huDvdRaw
    have huFour : 4 ∣ u - 1 := (dvd_mul_right 4 k).trans huOrder
    have huSucc : u + 1 ≤ (10 : ℕ) ^ 29 := Nat.succ_le_of_lt huHi
    rcases near_grouped_sixth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloor
        hu huMin huHi with hCoreCase | hSource
    · obtain ⟨a, j, F, ha, hj, hF, hCard, hShape⟩ := hCoreCase
      have hBound : 2 * (∏ d ∈ F, d) ≤ (10 : ℕ) ^ 29 :=
        (Nat.mul_le_mul_right _ (two_le_successor_coefficient ha)).trans (hShape ▸ huSucc)
      have hM := near_grouped_sixth_core_multiplier_mem hb hc hF hCard hBound
      have haOne := successor_exponent_one (by omega) ha huFour (hShape.trans (Nat.mul_assoc _ _ _))
      rw [haOne, pow_one] at hShape
      have huEq : u = 2 * 11 ^ j * (∏ d ∈ F, d) - 1 := by omega
      exact near_sixth_core_order_check hb hc hkList hM hj (huEq ▸ huLoFive)
        (huEq ▸ huHi) (huEq ▸ huOrder)
    · obtain ⟨a, j, d, ha, hj, hd, hShape⟩ := hSource
      have haOne := successor_exponent_one (by omega) ha huFour (hShape.trans (Nat.mul_assoc _ _ _))
      rw [haOne, pow_one] at hShape
      have huEq : u = 2 * 11 ^ j * d - 1 := by omega
      have huLoThree : 3 < u := by omega
      by_cases hdt : d = t
      · subst d
        rcases near_fifth_candidate_core_or_source htList with hCoreLow | hCoreHigh | hNested
        · have htFour : t ∈ nearFirstFourCandidateList b c := by
            simp [nearFirstFourCandidateList, hCoreLow]
          exact near_sixth_known_source_order_check hb hc hkList (Or.inl htFour) hj
            (huEq ▸ huLoThree) (huEq ▸ huHi) (huEq ▸ huPrime) (huEq ▸ huOrder)
        · exact near_sixth_known_source_order_check hb hc hkList (Or.inr hCoreHigh) hj
            (huEq ▸ huLoThree) (huEq ▸ huHi) (huEq ▸ huPrime) (huEq ▸ huOrder)
        · obtain ⟨d, hd, i, f, hi, hf, htShape⟩ := hNested
          have hdAll : d ∈ U := by
            simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
            tauto
          have htSucc : t + 1 ≤ 22 * (10 : ℕ) ^ 26 := Nat.succ_le_of_lt htHi
          have hiMax : i ≤ 25 := by
            by_contra! hiBig
            have hPow : (2 : ℕ) ^ 26 ≤ 2 ^ i * 11 ^ f :=
              (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hiBig).trans
                (Nat.le_mul_of_pos_right _ (by positivity))
            have hLow := Nat.mul_le_mul hPow (hUFloor d hdAll)
            have hUpper : 2 ^ i * 11 ^ f * d ≤ 22 * (10 : ℕ) ^ 26 := htShape ▸ htSucc
            exact (not_le_of_gt (by decide +kernel : 22 * (10 : ℕ) ^ 26 < 2 ^ 26 * L))
              (hLow.trans hUpper)
          have htEq : t = 2 ^ i * 11 ^ f * d - 1 := by omega
          have huFull : u = 2 * 11 ^ j * (2 ^ i * 11 ^ f * d - 1) - 1 :=
            huEq.trans (congrArg (fun x => 2 * 11 ^ j * x - 1) htEq)
          exact near_sixth_of_fifth_exterior_not_dvd_binary hb hc hkList (hFourCatalog hd)
            hi hiMax hf hj (htEq ▸ htLo) (htEq ▸ htHi) (huFull ▸ huLo) (huFull ▸ huHi)
            (huFull ▸ huOrder) (huFull ▸ huDvdRaw)
      · have hdFour : d ∈ ([p,q,r,s] : List ℕ) := by
          simpa only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, hdt] using hd
        exact near_sixth_known_source_order_check hb hc hkList (Or.inl (hFourCatalog hdFour)) hj
          (huEq ▸ huLoThree) (huEq ▸ huHi) (huEq ▸ huPrime) (huEq ▸ huOrder)
  have hUS : U ⊆ S := by
    intro d hd
    have hdTail := hU hd
    have hdHi : d ≤ 10 ^ 45 := by
      have huHiSmall : u ≤ 10 ^ 45 := huHi.le.trans (by decide +kernel)
      simp only [U, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hdTail).1, fun hdC => (Finset.mem_sdiff.mp hdTail).2
        (Finset.mem_insert_of_mem hdC)⟩, hdHi⟩
  have huSS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨huP, fun huC => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _
      (Finset.mem_insert_of_mem huC))⟩, huHi.le.trans (by decide +kernel)⟩
  have hcSS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hcP, hcC⟩,
    (close_prime_bounds hc).2.1.trans (by decide +kernel)⟩
  have huFresh : u ∉ U := fun huU => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ huU)
  have hcFresh : c ∉ insert u U := by
    intro hcIn
    rcases Finset.mem_insert.mp hcIn with hcEq | hcU
    · exact (Finset.mem_sdiff.mp hu).2
        (Finset.mem_union_left U (Finset.mem_insert.mpr (Or.inl hcEq.symm)))
    · exact (Finset.mem_sdiff.mp (hU hcU)).2 (Finset.mem_insert_self c C)
  have hOrdered : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hUCard : U.card = 5 := List.toFinset_card_of_nodup (hOrdered.imp ne_of_lt)
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin, ?_⟩
  change (insert c (insert u U)) ⊆ S ∧ (insert c (insert u U)).card = 7 ∧
    ∀ x ∈ insert c (insert u U), ¬ x ∣ 2 ^ padicValNat 2 n + 1
  refine ⟨Finset.insert_subset hcSS (Finset.insert_subset huSS hUS), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hcFresh, Finset.card_insert_of_notMem huFresh, hUCard]
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxc | hx
    · subst x
      exact (close_prime_not_dvd_even_seed hc hm4 he4).1
    rcases Finset.mem_insert.mp hx with hxu | hx
    · subst x
      exact huNo
    have hxP := (Finset.mem_sdiff.mp (hU hx)).1
    exact near_first_five_candidates_outside_binary hb hc hm4 hkEndpoint hpList hqList
      hrList hsList htList htHi x (List.mem_toFinset.mp hx) (hP x hxP).1

/-- Seven small exteriors in the close five-large window do not divide the binary seed. -/
theorem core45_near_seven_small_exteriors_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 7 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  obtain ⟨p, _, q, _, r, _, s, _, t, _, u, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV⟩ :=
    core45_near_six_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨insert c (insert u ([p,q,r,s,t] : List ℕ).toFinset), hV⟩

/-- In the close five-large window the sixth exterior exclusion leaves
seven binary half-indices. The three largest require exactly eighteen exteriors. -/
theorem core45_near_first_six_valuation_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      padicValNat 2 n / 2 ∈ nearSingleSophieSevenBinaryIndices ∧
        padicValNat 2 n ≤ 6022 ∧ n.factorization 11 ≤ 14552 ∧
        (S ∩ Q).card ≤ 6 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 270 ∧
        (2897 ≤ padicValNat 2 n / 2 → T.card = 18 ∧ (S ∩ Q).card = 6) := by
  dsimp only
  intro hCount hG
  exact core45_near_counts_and_bounds_of_seven_outside_binary
    h hS hm4 he4 hb hCore hc hcD hCount hG
    (core45_near_seven_small_exteriors_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG)

#print axioms core45_near_six_prefix_outside_binary
#print axioms core45_near_seven_small_exteriors_outside_binary
#print axioms core45_near_first_six_valuation_bounds

end OMA.Erdos1052Z11NearFirstSixValuationBounds
