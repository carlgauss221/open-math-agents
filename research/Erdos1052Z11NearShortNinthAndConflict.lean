import Erdos1052Z11NearOrderedSmallMinimaAtTwenty
import Erdos1052Z11NearNinthCorePrimeCatalog
import Erdos1052Z11NearNinthSourcePrimeCatalog
import Erdos1052Z11NearNinthMixedPrimeCatalog
import Erdos1052Z11Core45FarCandidatePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearShortNinthAndConflict

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_ninth_successor_shape)
open OMA.Erdos1052Z11NearNinthCorePrimeCatalog (near_ninth_core_candidate_mem)
open OMA.Erdos1052Z11NearNinthSourcePrimeCatalog (near_ninth_source_candidate_mem)
open OMA.Erdos1052Z11NearNinthMixedPrimeCatalog (near_ninth_mixed_candidate_mem)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList nearEightPrimeTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList nearNinePrimeTree near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11Core45FarCandidatePrimes (prime_of_mem_farSurvivorPrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

private def shortSubset : CoreTree → Bool
  | .leaf values =>
    values.all (fun x => if x < 10 ^ 30 then nearEightPrimeTree.contains x else true)
  | .branch _ pivot left right =>
    shortSubset left && (if pivot < 10 ^ 30 then shortSubset right else true)

private theorem near_eight_mem_of_short_tree {tree : CoreTree} {lo hi d : ℕ}
    (hValid : tree.valid lo hi = true) (hCheck : shortSubset tree = true)
    (hd : d ∈ tree.toList) (hSmall : d < 10 ^ 30) : d ∈ nearEightPrimeList := by
  induction tree generalizing lo hi with
  | leaf values =>
    have hRow := List.all_eq_true.mp hCheck d hd
    exact CoreTree.mem_of_contains (by simpa only [if_pos hSmall] using hRow)
  | branch size pivot left right ihLeft ihRight =>
    simp only [CoreTree.valid, Bool.and_eq_true] at hValid
    simp only [shortSubset, Bool.and_eq_true] at hCheck
    rcases List.mem_append.mp hd with hdLeft | hdRight
    · exact ihLeft hValid.2.1 hCheck.1 hdLeft
    · have hPivot := ((CoreTree.valid_spec hValid.2.2).2.2 d hdRight).1.trans_lt hSmall
      exact ihRight hValid.2.2 (by simpa only [if_pos hPivot] using hCheck.2) hdRight

private theorem near_eight_mem_of_short_nine {d : ℕ}
    (hd : d ∈ nearNinePrimeList) (hSmall : d < 10 ^ 30) : d ∈ nearEightPrimeList :=
  near_eight_mem_of_short_tree near_nine_prime_tree_valid (by decide +kernel) hd hSmall

/-- A ninth additional exterior below the short cutoff is catalogued. The
specified first two minima and sixth exterior also violate the required order. -/
theorem near_short_ninth_catalog_and_no_conflict {n b c p q r s t u v w z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let xs := [c, p, q, r, s, t, u, v, w, z]
    xs.Pairwise (· < ·) → xs.toFinset ⊆ S →
    (∀ i (hi : i < xs.length), ∀ d ∈ T \ (xs.take i).toFinset, xs[i] ≤ d) →
    p ∈ nearMinimumCandidates b c →
    (∀ d ∈ (xs.take 9).toFinset, d ∈ closePrimes ∨ d ∈ nearNinePrimeList) →
    (z < 10 ^ 30 → z ∈ nearNinePrimeList) ∧
      ¬ (p = 117845041088275939327 ∧ q = 1684930904856882839551 ∧
        u = 1915688278889500021618687) := by
  intro P T S xs hOrder hSub hMinima hpList hCatalogue
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let U := ([p, q, r, s, t, u, v, w] : List ℕ).toFinset
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change ∀ d ∈ P, d.Prime ∧ d ≠ 2 at hP
  have hT (d : ℕ) (hd : d ∈ xs) : d ∈ T :=
    (Finset.mem_filter.mp (hSub (List.mem_toFinset.mpr hd))).1
  have hDP : D ⊆ P :=
    Finset.insert_subset (Finset.mem_sdiff.mp (hT c (by simp [xs]))).1 hCP
  refine ⟨?_, ?_⟩
  · intro hzShort
    have hpFloor := near_first_candidate_floor hb hc hpList
    have hBounds (d : ℕ) (hd : d ∈ U) : c < d ∧ p ≤ d ∧ d < z := by
      simp [U] at hd
      simp [xs] at hOrder
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hUP : U ⊆ P \ D := by
      intro d hd
      have hdT : d ∈ T := hT d (by
        exact List.mem_cons_of_mem c (List.mem_append_left [z] (List.mem_toFinset.mp hd)))
      obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hdT
      have hdC' := (hBounds d hd).1.ne'
      exact Finset.mem_sdiff.mpr ⟨hdP, fun hdD =>
        (Finset.mem_insert.mp hdD).elim hdC' hdC⟩
    have hUFloor (d : ℕ) (hd : d ∈ U) : 41000000000000000000 ≤ d :=
      (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
        (hpFloor.trans (hBounds d hd).2.1)
    have hTailEq : T \ (xs.take 9).toFinset = P \ (D ∪ U) := by
      ext d
      change d ∈ (P \ C) \ (c :: [p, q, r, s, t, u, v, w]).toFinset ↔
        d ∈ P \ (insert c C ∪ U)
      rw [List.toFinset_cons]
      change d ∈ (P \ C) \ insert c U ↔ d ∈ P \ (insert c C ∪ U)
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      tauto
    have hzOut : z ∉ (xs.take 9).toFinset := by
      simp [xs] at hOrder ⊢
      omega
    have hzP : z ∈ P \ (D ∪ U) := hTailEq ▸
      Finset.mem_sdiff.mpr ⟨hT z (by simp [xs]), hzOut⟩
    have hzMin (d : ℕ) (hd : d ∈ P \ (D ∪ U)) : z ≤ d :=
      hMinima 9 (by change 9 < 10; decide) d (hTailEq.symm ▸ hd)
    have hzPrime : z.Prime := (hP z (Finset.mem_sdiff.mp hzP).1).1
    have hzFloor : 58922351164924629223 ≤ z :=
      hpFloor.trans (hBounds p (by simp [U])).2.2.le
    have hzHi : z < 5 * 10 ^ 37 + 15 := hzShort.trans (by decide)
    have hEarlier (d : ℕ) (hd : d ∈ U) : d ∈ nearEightPrimeList := by
      obtain ⟨_, hpd, hdz⟩ := hBounds d hd
      have hdPrefix : d ∈ (xs.take 9).toFinset := by
        change d ∈ (c :: [p, q, r, s, t, u, v, w]).toFinset
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem c (List.mem_toFinset.mp hd))
      have hdNotClose : d ∉ closePrimes := by
        intro hdClose
        have hCloseBound := (close_prime_bounds hdClose).2.1
        omega
      exact near_eight_mem_of_short_nine
        ((hCatalogue d hdPrefix).resolve_left hdNotClose) (hdz.trans hzShort)
    rcases near_sixteen_ninth_successor_shape hP E hm4 he4 hb hc hDP hUP hUFloor
        hzP hzMin (hzHi.trans (by decide)) with
      ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
      ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
      ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_ninth_core_candidate_mem hb hc hzPrime hzFloor hzHi ha hj hF hCard hShape
    · exact near_ninth_source_candidate_mem hzPrime hzFloor hzHi (hEarlier d hd) ha hj hShape
    · exact near_ninth_mixed_candidate_mem hb hc hzPrime hzFloor hzHi
        (hEarlier d hd) hf hfHi ha hj hShape
  · rintro ⟨rfl, rfl, rfl⟩
    let d := 935394667426513682431
    have hdPrime : d.Prime := prime_of_mem_farSurvivorPrimes (by decide +kernel)
    have huP : 1915688278889500021618687 ∈ P :=
      (Finset.mem_sdiff.mp (hT _ (by simp [xs]))).1
    have hdP : d ∈ P := (facts hP supported_eleven E).1 d hdPrime
      (by decide) (by decide) _ huP (by decide +kernel)
    have hdOutside : d ∉ C :=
      (by decide +kernel : ∀ b ∈ partners, 935394667426513682431 ∉ coreWith2179742219647188991 b) b hb
    have hdc : d ≠ c := by
      have hcBound := (close_prime_bounds hc).2.1
      dsimp [d]
      omega
    have hdAfter : d ∈ T \ (xs.take 2).toFinset := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hdP, hdOutside⟩, ?_⟩
      change d ∉ ([c, 117845041088275939327] : List ℕ).toFinset
      simp [hdc, show d ≠ 117845041088275939327 by decide]
    exact (by decide : ¬ 1684930904856882839551 ≤ d)
      (hMinima 2 (by change 2 < 10; decide) d hdAfter)

#print axioms near_short_ninth_catalog_and_no_conflict

end OMA.Erdos1052Z11NearShortNinthAndConflict
