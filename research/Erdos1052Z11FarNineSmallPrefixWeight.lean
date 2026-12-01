import Erdos1052Z11FarNineSmallPrefixWeightChecks
import Erdos1052Z11FarFirstSixWeightBounds
import Erdos1052Z11FarFirstNineValuationBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineSmallPrefixWeight

open scoped BigOperators
open OMA.Erdos1052Z11FarFirstSixWeightBounds (far_first_six_weight_le_282)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11FarLateSuccessorShapes
  (far_late_successor_shape far_eighth_core_shape_of_no_exterior_factor
    far_late_mixed_not_of_big_source)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open OMA.Erdos1052Z11FarLateCoreMultipliers
  (far_late_core_multiplier_mem far_late_small_free_eq_907039141)
open OMA.Erdos1052Z11FarNineCatalogData
  (farEighthPrimeList farNinePrimeList far_eighth_prime_list_subset_nine)
open OMA.Erdos1052Z11FarEighthPrimeCatalog
  (far_eighth_earlier_candidate_mem far_eighth_source_candidate_mem far_eighth_core_candidate_mem)
open OMA.Erdos1052Z11FarNinthCorePrimeCatalog
  (far_ninth_core_candidate_mem far_ninth_mixed_candidate_mem)
open OMA.Erdos1052Z11FarNinthSourcePrimeCatalog (far_ninth_source_candidate_mem)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_le_successor_coefficient from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- The ordered prefix includes every rank minimum and the individual
catalogue membership and upper bounds for ranks seven through nine. -/
theorem core45_far_nine_prefix_with_minima {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let S := (P \ coreWith2179742219647188991 b).filter (fun p => p ≤ 10 ^ 45)
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 528 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
      ∃ p q r s t u v w y : ℕ,
        U = ([p, q, r, s, t, u, v, w, y] : List ℕ).toFinset ∧
        (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
        t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧
        u < 10 ^ 26 ∧
        (padicValNat 2 (v + 1) + padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤ 246) ∧
        (∀ x ∈ S, x ≠ p → x ≠ q → r ≤ x)
        ∧ v ∈ seventhCandidates b ∧ w ∈ farEighthPrimeList ∧ y ∈ farNinePrimeList ∧
        v < 12 * 10 ^ 26 ∧ w < 11 * 10 ^ 27 ∧ y < 18 * 10 ^ 28 ∧
        (let xs : List ℕ := [p, q, r, s, t, u, v, w, y]
         ∀ (k : ℕ) (hk : k < 9), ∀ x ∈ S \ (xs.take k).toFinset, xs[k]'hk ≤ x) := by
  intro P S
  let C := coreWith2179742219647188991 b
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
      hPair, hrList, hsList, htList, huList, hvList, _, _, huFloor,
      hpq, hqr, hrs, hst, htu, huv, hvw, hwy, huHi, hvHi, hwHi, hyHi,
      hPMin, hQMin, hRMin, hSMin, hTMin, hUMin, hVMin, hWMin, hYMin,
      _, _, _, _, _, _, _, _, _, _, _, _,
      hWSupport, hWSource, _, _, hYSupport⟩ := far_ninth_short_minimum h hS hm4 he4 hb hCore hAbsent
  have hpFirst : p ∈ farFirsts b := by
    obtain ⟨hIndependent, hpHi, _⟩ := Finset.mem_filter.mp hPair
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).1, hpHi⟩
  have hqImage : q ∈ (weightedSecondPairs b).image Prod.snd :=
    Finset.mem_image_of_mem Prod.snd hPair
  have hrHi : r < (10 : ℕ) ^ 26 := by omega
  have hsHi : s < (10 : ℕ) ^ 26 := by omega
  have htHi : t < (10 : ℕ) ^ 26 := by omega
  have hvCut : v < 12 * (10 : ℕ) ^ 26 := hvHi
  let U₇ : Finset ℕ := {p,q,r,s,t,u,v}
  let U₈ := insert w U₇
  let xs : List ℕ := [p,q,r,s,t,u,v,w,y]
  let U₉ := xs.toFinset
  let L : ℕ := 58922351164924629223
  have hpLo : L ≤ p := (by decide +kernel : ∀ b ∈ partners, ∀ p ∈ farFirsts b,
    58922351164924629223 ≤ p) b hb p hpFirst
  have hwLo : L ≤ w := by omega
  have hBigW : 177917354031751407391 ≤ w := by
    have hFloor : 177917354031751407391 ≤ seventhCoreFloor b :=
      (by decide +kernel : ∀ b ∈ partners, 177917354031751407391 ≤ seventhCoreFloor b) b hb
    omega
  have hU₇Floor : ∀ d ∈ U₇, L ≤ d := by
    intro d hd
    simp only [U₇, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hU₈Floor : ∀ d ∈ U₈, L ≤ d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hwLo
    · exact hU₇Floor d hd
  have hU₇Catalog : U₇ ⊆ farSevenExteriorCandidates b := by
    intro d hd
    simp only [U₇, Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [farSevenExteriorCandidates, Finset.mem_union, Finset.mem_filter]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hpFirst, true_or]
    · simp only [hqImage, or_true, true_or]
    · simp only [hrList, hrHi, and_self, or_true, true_or]
    · simp only [hsList, hsHi, and_self, or_true, true_or]
    · simp only [htList, htHi, and_self, or_true, true_or]
    · simp only [huList, huHi, and_self, or_true, true_or]
    · simp only [hvList, hvCut, and_self, or_true]
  have hOrdered : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hU₉Card : U₉.card = 9 := List.toFinset_card_of_nodup (hOrdered.imp ne_of_lt)
  have hySmall : y < 10 ^ 45 := hyHi.trans_le (by decide +kernel)
  have memSmall {D : Finset ℕ} {a : ℕ} (hCD : C ⊆ D) (ha : a ∈ P \ D)
      (haHi : a ≤ 10 ^ 45) : a ∈ S := by
    obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haP, fun haC => haOut (hCD haC)⟩, haHi⟩
  have hD₁ : C ⊆ insert p C := Finset.subset_insert p C
  have hD₂ := hD₁.trans (Finset.subset_insert q _)
  have hD₃ := hD₂.trans (Finset.subset_insert r _)
  have hD₄ := hD₃.trans (Finset.subset_insert s _)
  have hD₅ := hD₄.trans (Finset.subset_insert t _)
  have hD₆ := hD₅.trans (Finset.subset_insert u _)
  have hD₇ := hD₆.trans (Finset.subset_insert v _)
  have hD₈ := hD₇.trans (Finset.subset_insert w _)
  have hU₉S : U₉ ⊆ S := by
    intro d hd
    simp only [U₉, xs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memSmall (Finset.Subset.refl C) hp (by omega)
    · exact memSmall hD₁ hq (by omega)
    · exact memSmall hD₂ hr (by omega)
    · exact memSmall hD₃ hs (by omega)
    · exact memSmall hD₄ ht (by omega)
    · exact memSmall hD₅ hu (by omega)
    · exact memSmall hD₆ hv (by omega)
    · exact memSmall hD₇ hw (by omega)
    · exact memSmall hD₈ hy hySmall.le
  have hU₉Eq : U₉ = insert y U₈ := by
    ext d
    simp [U₉, U₈, U₇, xs, or_left_comm, or_comm]
  have hU₈P : U₈ ⊆ P := by
    intro d hd
    have hdS := hU₉S (hU₉Eq.symm ▸ Finset.mem_insert_of_mem hd)
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hdS).1).1
  have hC₇ : insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))) =
      C ∪ U₇ := by
    ext d
    simp [U₇, or_left_comm]
  have hC₈ :
      insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) =
      C ∪ U₈ := by
    rw [hC₇]
    ext d
    simp [U₈, or_comm]
  rw [hC₇] at hw hWSupport
  rw [hC₈] at hy hYSupport
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  have hwCase : (∃ d, (d,w) ∈ eighthSourcePairs b) ∨
      ∃ a j M : ℕ, 1 ≤ a ∧ a ≤ 93 ∧ j ≤ 26 ∧ M ∈ farLateCoreMultiplierList b ∧
        w + 1 = 2 ^ a * 11 ^ j * M := by
    by_cases hSource : ∃ d ∈ U₇, d ∣ w + 1
    · obtain ⟨d, hd, hdDvd⟩ := hSource
      exact Or.inl ⟨d, (hWSource d hd hdDvd).1⟩
    · have hNo : ∀ d ∈ U₇, ¬ d ∣ w + 1 := fun d hd hdDvd => hSource ⟨d, hd, hdDvd⟩
      obtain ⟨a, j, F, ha, haMax, hj, hF, hShape⟩ :=
        far_eighth_core_shape_of_no_exterior_factor hP E hm4 he4 hb hCoreP hwP hwOut
          hWSupport hwHi hNo
      have hBound : 2 * (∏ d ∈ F, d) ≤ 18 * (10 : ℕ) ^ 28 := by
        calc
          _ ≤ 2 ^ a * 11 ^ j * ∏ d ∈ F, d :=
            Nat.mul_le_mul_right _ (two_le_successor_coefficient ha)
          _ = w + 1 := hShape.symm
          _ ≤ _ := by omega
      exact Or.inr ⟨a, j, _, ha, haMax, hj, far_late_core_multiplier_mem hb hF hBound, hShape⟩
  have hyFloor : L ≤ y := by omega
  have hyHiCut : y < 18 * (10 : ℕ) ^ 28 := hyHi
  have hySucc : y + 1 ≤ 18 * (10 : ℕ) ^ 28 := Nat.succ_le_of_lt hyHiCut
  have hyCase :
      (∃ a j M : ℕ, 1 ≤ a ∧ j ≤ 27 ∧ M ∈ farLateCoreMultiplierList b ∧
        y + 1 = 2 ^ a * 11 ^ j * M) ∨
      (∃ d ∈ U₈, ∃ a j : ℕ, 1 ≤ a ∧ j ≤ 8 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∨
      (∃ d ∈ U₇, y + 1 = 2 * d * 907039141) := by
    rcases far_late_successor_shape hP E hm4 he4 hb hCoreP hU₈P hU₈Floor
        hyP hyOut hYSupport hyHi with hCoreCase | hExteriorCase | hMixed
    · obtain ⟨a, j, F, ha, hj, hF, hShape⟩ := hCoreCase
      have hBound : 2 * (∏ d ∈ F, d) ≤ 18 * (10 : ℕ) ^ 28 :=
        (Nat.mul_le_mul_right _ (two_le_successor_coefficient ha)).trans
          (hShape ▸ hySucc)
      exact Or.inl ⟨a, j, _, ha, hj, far_late_core_multiplier_mem hb hF hBound, hShape⟩
    · exact Or.inr (Or.inl hExteriorCase)
    · obtain ⟨d, hd, f, hf, hShape⟩ := hMixed
      have hdU : d ∈ U₇ := (Finset.mem_insert.mp hd).resolve_left
        (fun hdW => far_late_mixed_not_of_big_source hb hyHi (hdW.symm ▸ hBigW) hf hShape)
      have hfHi : f < 2147477503 := by
        by_contra! hfBig
        have hdLo := hU₇Floor d hdU
        have hLow := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdLo) hfBig
        have hHigh : 2 * d * f ≤ 18 * (10 : ℕ) ^ 28 := hShape ▸ hySucc
        exact (not_le_of_gt (by decide +kernel :
          18 * (10 : ℕ) ^ 28 < 2 * L * 2147477503)) (hLow.trans hHigh)
      rw [far_late_small_free_eq_907039141 hb hf hfHi] at hShape
      exact Or.inr (Or.inr ⟨d, hdU, hShape⟩)
  have hwCatalog : w ∈ farEighthPrimeList := by
    rcases hwCase with ⟨d, hpPair⟩ | ⟨a, j, M, ha, _, hj, hM, hShape⟩
    · exact far_eighth_source_candidate_mem hpPair
    · exact far_eighth_core_candidate_mem hb (hP w hwP).1 hwLo hwHi ha hj hM hShape
  have hEighthCatalog {d : ℕ} (hd : d ∈ U₈) : d ∈ farEighthPrimeList := by
    rcases Finset.mem_insert.mp hd with hdW | hdU
    · exact hdW.symm ▸ hwCatalog
    · exact far_eighth_earlier_candidate_mem hb (hU₇Catalog hdU)
  have hyCatalog : y ∈ farNinePrimeList := by
    rcases hyCase with ⟨a, j, M, ha, hj, hM, hShape⟩ |
        ⟨d, hd, a, j, ha, hj, hShape⟩ | ⟨d, hd, hShape⟩
    · exact far_ninth_core_candidate_mem hb (hP y hyP).1 hyFloor hyHiCut ha hj hM hShape
    · exact far_ninth_source_candidate_mem (hP y hyP).1 hyFloor hyHiCut
        (hEighthCatalog hd) ha hj hShape
    · exact far_ninth_mixed_candidate_mem (hP y hyP).1 hyFloor hyHiCut
        (far_eighth_earlier_candidate_mem hb (hU₇Catalog hd)) hShape
  have hCatalog (d : ℕ) (hd : d ∈ U₉) : d ∈ farNinePrimeList := by
    rw [hU₉Eq] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hyCatalog
    · exact far_eighth_prime_list_subset_nine d (hEighthCatalog hd)
  have hFirstSix := far_first_six_weight_le_282 hb hPair hrList hsList htList huList
    hpq hqr hrs hst htu huHi
  let V := ([v, w, y] : List ℕ).toFinset
  have hVNoDup : ([v, w, y] : List ℕ).Nodup := by
    simp [ne_of_lt hvw, ne_of_lt hwy, ne_of_lt (hvw.trans hwy)]
  have hVCard : V.card = 3 := List.toFinset_card_of_nodup hVNoDup
  have hVSub : V ⊆ U₉ := by
    intro d hd
    simp only [V, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [U₉, xs]
  have hLate := late_three_weight_le (fun d hd => hCatalog d (hVSub hd)) hVCard
  change (∑ p ∈ ([v, w, y] : List ℕ).toFinset, padicValNat 2 (p + 1)) ≤ 246 at hLate
  rw [List.sum_toFinset _ hVNoDup] at hLate
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hLate
  have hMinRest (x : ℕ) (hx : x ∈ S) (hxp : x ≠ p) (hxq : x ≠ q) : r ≤ x := by
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1
    exact hRMin x (Finset.mem_sdiff.mpr ⟨hxP, by simpa [hxp, hxq] using hxC⟩)
  have hRankMin (k : ℕ) (hk : k < 9) (x : ℕ)
      (hx : x ∈ S \ (xs.take k).toFinset) : xs[k]'hk ≤ x := by
    obtain ⟨hxS, hxEarlier⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1
    have hxRemaining : x ∈ P \ (C ∪ (xs.take k).toFinset) :=
      Finset.mem_sdiff.mpr ⟨hxP, Finset.notMem_union.mpr ⟨hxC, hxEarlier⟩⟩
    interval_cases k <;>
      first
      | apply hPMin
      | apply hQMin
      | apply hRMin
      | apply hSMin
      | apply hTMin
      | apply hUMin
      | apply hVMin
      | apply hWMin
      | apply hYMin
    all_goals
      simpa [xs, P, C, List.take, Finset.mem_sdiff, or_assoc, or_left_comm, or_comm,
        and_assoc, and_left_comm, and_comm] using hxRemaining
  refine ⟨U₉, hU₉S, hU₉Card, ?_, hCatalog, p, q, r, s, t, u, v, w, y,
    rfl, hPair, hrList, hsList, htList, huList,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, huHi, by omega, hMinRest,
    hvList, hwCatalog, hyCatalog, hvCut, hwHi, hyHiCut, hRankMin⟩
  dsimp only [U₉]
  rw [List.sum_toFinset _ (hOrdered.imp ne_of_lt)]
  simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- The first nine far exteriors with their rank constraints and total binary weight bound. -/
theorem core45_far_ordered_nine_small_prefix {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let S := (P \ coreWith2179742219647188991 b).filter (fun p => p ≤ 10 ^ 45)
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 528 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
      ∃ p q r s t u v w y : ℕ,
        U = ([p, q, r, s, t, u, v, w, y] : List ℕ).toFinset ∧
        (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
        t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧
        u < 10 ^ 26 ∧
        (padicValNat 2 (v + 1) + padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤ 246) ∧
        (∀ x ∈ S, x ≠ p → x ≠ q → r ≤ x) := by
  obtain ⟨U, hUS, hCard, hWeight, hCatalog, p, q, r, s, t, u, v, w, y,
      hUEq, hPair, hrList, hsList, htList, huList, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
      huHi, hLate, hMinRest, _⟩ := core45_far_nine_prefix_with_minima h hS hm4 he4 hb hCore hAbsent
  exact ⟨U, hUS, hCard, hWeight, hCatalog, p, q, r, s, t, u, v, w, y,
    hUEq, hPair, hrList, hsList, htList, huList, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    huHi, hLate, hMinRest⟩

/-- The ordered certificate gives the original estimate for the weight of the nine primes. -/
theorem core45_far_nine_small_prefix_weight_le_528 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let S := (P \ coreWith2179742219647188991 b).filter (fun p => p ≤ 10 ^ 45)
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 528 ∧ ∀ p ∈ U, p ∈ farNinePrimeList := by
  obtain ⟨U, hUS, hCard, hWeight, hCatalog, _⟩ :=
    core45_far_ordered_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  exact ⟨U, hUS, hCard, hWeight, hCatalog⟩

/-- The original prefix estimate follows from the bound for six ordered entries. -/
theorem core45_far_nine_small_prefix_weight {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let S := (P \ coreWith2179742219647188991 b).filter (fun p => p ≤ 10 ^ 45)
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 567 ∧ ∀ p ∈ U, p ∈ farNinePrimeList := by
  obtain ⟨U, hUS, hCard, hWeight, hCatalog⟩ :=
    core45_far_nine_small_prefix_weight_le_528 h hS hm4 he4 hb hCore hAbsent
  exact ⟨U, hUS, hCard, hWeight.trans (by decide), hCatalog⟩

#print axioms core45_far_nine_prefix_with_minima
#print axioms core45_far_ordered_nine_small_prefix
#print axioms core45_far_nine_small_prefix_weight
#print axioms core45_far_nine_small_prefix_weight_le_528

end OMA.Erdos1052Z11FarNineSmallPrefixWeight
