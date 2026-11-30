import Erdos1052Z11ExactTwelveExteriorCuts
import Erdos1052Z11TwelveNinthSourceSieve
import Erdos1052Z11TwelveNinthSourcePrimes

namespace OMA.Erdos1052Z11TwelveNinthSupplyingCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthEarlierCandidates eighthSourcePairs)
open OMA.Erdos1052Z11EighthSupplyingCases (eighth_source_pair_primality)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11ExactTwelveExteriorCuts (exact_twelve_exterior_cases)
open OMA.Erdos1052Z11TwelveNinthSourceSieve
  (ninthEarlierCandidates ninthSourcePairs ninth_source_cases)
open OMA.Erdos1052Z11TwelveNinthSourcePrimes
  (ninthSourcePrimes prime_of_mem_ninthSourcePrimes)
open private additionalPairs additionalPairTable from Erdos1052Z11TwelveNinthSourceSieve

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

/-- Every listed pair has a prime ninth entry. -/
theorem ninth_source_pair_primality {b d y : ℕ} (hb : b ∈ partners)
    (hy : (d, y) ∈ ninthSourcePairs b) : y.Prime := by
  change (d, y) ∈ eighthSourcePairs b ∪ additionalPairs b at hy
  rcases Finset.mem_union.mp hy with hOld | hNew
  · exact eighth_source_pair_primality hb hOld
  · have hCovered : ∀ pair ∈ additionalPairTable.toFinset, pair.2 ∈ ninthSourcePrimes := by
      decide +kernel
    exact prime_of_mem_ninthSourcePrimes (hCovered (d, y) (Finset.mem_filter.mp hNew).1)

/-- The earlier candidate union covers all eight entries of an admissible prefix. -/
theorem ninth_earlier_of_prefix {b p q r s t u v w : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hr : r ∈ secondCandidates b)
    (hs : s ∈ shortFourthCandidates b) (ht : t ∈ fifthCandidates b)
    (hu : u ∈ sixthCandidates b) (hv : v ∈ seventhCandidates b)
    (hw : w ∈ twelveEighthCandidates b) (hrs : r < s) :
    ({p, q, r, s, t, u, v, w} : Finset ℕ) ⊆ ninthEarlierCandidates b := by
  have hFirstSeven : ({p, q, r, s, t, u, v} : Finset ℕ) ⊆ eighthEarlierCandidates b := by
    obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
    obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
    obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
    obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hs
    intro d hd
    change d ∈ ((earlierCandidates b ∪ fifthCandidates b) ∪ sixthCandidates b) ∪ seventhCandidates b
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpFar)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hqFar)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hrs.trans hsHi⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    · exact Finset.mem_union_right _ hv
  intro d hd
  change d ∈ eighthEarlierCandidates b ∪ twelveEighthCandidates b
  have hMem : d ∈ ({p, q, r, s, t, u, v} : Finset ℕ) ∨ d = w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    tauto
  rcases hMem with hFirst | rfl
  · exact Finset.mem_union_left _ (hFirstSeven hFirst)
  · exact Finset.mem_union_right _ hw

private theorem eight_below_ninth {P C : Finset ℕ} {p q r s t u v w y : ℕ}
    (hp : p ∈ P \ C) (hq : q ∈ P \ insert p C) (hr : r ∈ P \ insert q (insert p C))
    (hs : s ∈ P \ insert r (insert q (insert p C)))
    (ht : t ∈ P \ insert s (insert r (insert q (insert p C))))
    (hu : u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))))
    (hv : v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))))
    (hw : w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))))
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (htu : t < u) (huv : u < v) (hvw : v < w) (hwy : w < y)
    (hNinth : ∀ d ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))), y ≤ d) :
    let U : Finset ℕ := {p, q, r, s, t, u, v, w}
    (P \ C).filter (· < y) = U ∧ U.card = 8 ∧
    C ⊆ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) := by
  let D := insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))))
  let U : Finset ℕ := {p, q, r, s, t, u, v, w}
  have hUnion : D = C ∪ U := by
    ext d
    simp only [D, U, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      or_assoc, or_left_comm, or_comm]
  have hCoreSub : C ⊆ D := by
    rw [hUnion]
    exact Finset.subset_union_left
  have hOld {a : ℕ} {F : Finset ℕ} (ha : a ∈ P \ F) (hCF : C ⊆ F) : a ∈ P \ C :=
    Finset.sdiff_subset_sdiff (Finset.Subset.rfl) hCF ha
  have hOne := Finset.subset_insert p C
  have hTwo := hOne.trans (Finset.subset_insert q _)
  have hThree := hTwo.trans (Finset.subset_insert r _)
  have hFour := hThree.trans (Finset.subset_insert s _)
  have hFive := hFour.trans (Finset.subset_insert t _)
  have hSix := hFive.trans (Finset.subset_insert u _)
  have hSeven := hSix.trans (Finset.subset_insert v _)
  have hEarly : ∀ d ∈ U, d ∈ P \ C ∧ d < y := by
    intro d hd
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hp, hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans (huv.trans (hvw.trans hwy))))))⟩
    · exact ⟨hOld hq hOne, hqr.trans (hrs.trans (hst.trans (htu.trans (huv.trans (hvw.trans hwy)))))⟩
    · exact ⟨hOld hr hTwo, hrs.trans (hst.trans (htu.trans (huv.trans (hvw.trans hwy))))⟩
    · exact ⟨hOld hs hThree, hst.trans (htu.trans (huv.trans (hvw.trans hwy)))⟩
    · exact ⟨hOld ht hFour, htu.trans (huv.trans (hvw.trans hwy))⟩
    · exact ⟨hOld hu hFive, huv.trans (hvw.trans hwy)⟩
    · exact ⟨hOld hv hSix, hvw.trans hwy⟩
    · exact ⟨hOld hw hSeven, hwy⟩
  have hFilter : (P \ C).filter (· < y) = U := by
    ext d
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hdy⟩
      obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hd
      by_contra hdU
      have hdD : d ∉ D := hUnion ▸ fun hd => (Finset.mem_union.mp hd).elim hdC hdU
      exact (not_lt_of_ge (hNinth d (Finset.mem_sdiff.mpr ⟨hdP, hdD⟩))) hdy
    · exact hEarly d
  have hDCard : D.card = C.card + 8 := by
    simp only [D, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hp).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hr).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hs).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ht).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2]
  have hDisjoint : Disjoint C U := by
    apply Finset.disjoint_left.mpr
    intro d hdC hdU
    exact (Finset.mem_sdiff.mp (hEarly d hdU).1).2 hdC
  have hUCard : U.card = 8 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hCoreSub
    rw [hUnion, Finset.union_sdiff_cancel_left hDisjoint, ← hUnion, hDCard] at hCard
    exact Nat.add_right_cancel (hCard.trans (Nat.add_comm C.card 8))
  exact ⟨hFilter, hUCard, hCoreSub⟩

/-- Classify an earlier exterior divisor of the ninth successor in either twelve-prime profile. -/
theorem twelve_ninth_supplying_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 12 → ∃ y ∈ P \ C,
      let U := (P \ C).filter (· < y)
      U.card = 8 ∧ y < 13400000000000000000000000000 ∧
      (∀ d ∈ U, d ∣ y + 1 → (d, y) ∈ ninthSourcePairs b ∧
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ U, ∀ e ∈ U, d ∣ y + 1 → e ∣ y + 1 → d = e) ∧
      ((∀ d ∈ U, ¬ d ∣ y + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 12 → _
  intro hTwelve
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, x, z, Z, _,
    hPair, hrList, hsList, htList, huList, hvList, hwList, _, _, _, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    _, _, _, _, _, _, _, _, hyHi, _, _, _, _, _, _, _, _, hNinth, _, hShape, hUnique, hCoreSupport, _, _⟩ :=
    exact_twelve_exterior_cases h hS hm4 he4 hb hCore hAbsent hTwelve
  let U : Finset ℕ := {p, q, r, s, t, u, v, w}
  obtain ⟨hFilter, hUCard, hCoreSub⟩ := eight_below_ninth hp hq hr hs ht hu hv hw hpq hqr hrs hst htu huv hvw hwy hNinth
  have hyP : y ∈ P := (Finset.mem_sdiff.mp hy).1
  have hyPrime : y.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hyP).1).2
  have hCatalog : U ⊆ ninthEarlierCandidates b :=
    ninth_earlier_of_prefix hb hPair hrList hsList htList huList hvList hwList hrs
  refine ⟨y, Finset.sdiff_subset_sdiff Finset.Subset.rfl hCoreSub hy, ?_⟩
  dsimp only
  rw [hFilter]
  refine ⟨hUCard, hyHi, ?_, hUnique, hCoreSupport⟩
  intro d hd hDiv
  obtain ⟨a, j, haLo, haHi, hj, hEq⟩ := hShape d hd hDiv
  exact ⟨ninth_source_cases hb (hCatalog hd) haLo haHi hj hEq hyHi hyPrime,
    a, j, haLo, haHi, hj, hEq⟩

end OMA.Erdos1052Z11TwelveNinthSupplyingCases
