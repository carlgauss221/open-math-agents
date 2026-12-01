import Erdos1052Z11FarFirstNineValuationBounds
import Erdos1052Z11FarNinePrimeSeedExclusions
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSmallElevenProductAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor)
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
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_le_successor_coefficient from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- The unconditional short ninth-minimum theorem places all nine primes in
the common far catalog using the core, source, and mixed successor shapes. -/
theorem core45_far_nine_small_exteriors_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∃ U ⊆ S, U.card = 9 ∧ ∀ p ∈ U, p ∈ farNinePrimeList := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  change ∃ U ⊆ S, U.card = 9 ∧ ∀ p ∈ U, p ∈ farNinePrimeList
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
      hPair, hrList, hsList, htList, huList, hvList, _, _, huFloor,
      hpq, hqr, hrs, hst, htu, huv, hvw, hwy, huHi, hvHi, hwHi, hyHi,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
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
  refine ⟨U₉, hU₉S, hU₉Card, ?_⟩
  intro d hd
  rw [hU₉Eq] at hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact hyCatalog
  · exact far_eighth_prime_list_subset_nine d (hEighthCatalog hd)

/-- Removing an avoiding prefix leaves at most the specified number of
factors under the uniform small cutoff. -/
theorem small_seed_product_le_of_avoiding_prefix {S U : Finset ℕ} {Y k : ℕ}
    (hUS : U ⊆ S) (hCount : S.card ≤ U.card + k)
    (hSmall : ∀ p ∈ S, p ≤ 10 ^ 45) (hAvoid : ∀ p ∈ U, ¬ p ∣ Y) :
    (∏ p ∈ S.filter (fun p => p ∣ Y), p) ≤ (10 : ℕ) ^ (45 * k) := by
  let K := S.filter (fun p => p ∣ Y)
  have hSub : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpDvd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hAvoid p hpU hpDvd⟩
  have hRest : (S \ U).card ≤ k := by
    rw [Finset.card_sdiff_of_subset hUS]
    omega
  have hKCard : K.card ≤ k := (Finset.card_le_card hSub).trans hRest
  calc
    _ ≤ ∏ _p ∈ K, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => hSmall p (Finset.mem_of_mem_filter _ hp)
    _ = ((10 : ℕ) ^ 45) ^ K.card := Finset.prod_const _
    _ ≤ ((10 : ℕ) ^ 45) ^ k := Nat.pow_le_pow_right (by decide) hKCard
    _ = _ := (pow_mul (10 : ℕ) 45 k).symm

/-- No member of the unconditional nine-prime prefix divides the normalized
eleven seed in the far exponent window. -/
theorem core45_far_small_eleven_product_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 5 → (e / 2).Prime → e / 2 ≤ 21109 →
      (∏ p ∈ S.filter (fun p => p ∣ (1 + 11 ^ e) / 122), p) ≤ 10 ^ 270 := by
  intro P T S G e hCount hG htPrime htHi
  change e % 4 = 2 at he4
  obtain ⟨U, hUS, hUCard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSize : S.card ≤ U.card + 6 := by omega
  have htLo : 191 ≤ e / 2 := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  have htOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have heEq : 2 * (e / 2) = e := by omega
  have hFloor : farNinePrimeList.all (fun p => decide ((122 : ℕ) < p)) = true := by
    decide +kernel
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hAvoid (p : ℕ) (hp : p ∈ U) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
    intro hDvd
    have hpList := hCat p hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hUS hp)).1).1
    have hpPrime := (hP p hpP).1
    have hpBig : 122 < p := of_decide_eq_true (List.all_eq_true.mp hFloor p hpList)
    have hpRaw := (eleven_normalized_dvd_iff he4 hpPrime hpBig).mp hDvd
    rw [← heEq] at hpRaw
    have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime (by omega)
      htPrime htOdd hpRaw
    exact far_nine_prime_eleven_not_dvd p hpList (e / 2) htPrime htLo
      (htHi.trans_lt (by decide)) hOrder (by simpa only [Nat.add_comm] using hpRaw)
  exact small_seed_product_le_of_avoiding_prefix hUS hSize (fun p hp => (Finset.mem_filter.mp hp).2) hAvoid

#print axioms core45_far_nine_small_exteriors_catalog
#print axioms small_seed_product_le_of_avoiding_prefix
#print axioms core45_far_small_eleven_product_le_at_twenty

end OMA.Erdos1052Z11FarSmallElevenProductAtTwenty
