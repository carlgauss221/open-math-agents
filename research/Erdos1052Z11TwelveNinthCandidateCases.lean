import Erdos1052Z11TwelveNinthSupplyingCases
import Erdos1052Z11TwelveNinthCoreSieve
import Erdos1052Z11TwelveNinthCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveNinthCandidateCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11ExactTwelveExteriorCuts (exact_twelve_exterior_cases)
open OMA.Erdos1052Z11TwelveNinthSupplyingCases (ninth_earlier_of_prefix ninth_source_pair_primality)
open OMA.Erdos1052Z11TwelveNinthSourceSieve (ninthEarlierCandidates ninthSourcePairs ninth_source_cases)
open OMA.Erdos1052Z11TwelveNinthCoreMultiplier (shape_in_ninth_multipliers)
open OMA.Erdos1052Z11TwelveNinthCoreSieve (ninthCoreFloor ninthCoreCandidates ninth_core_cases)
open OMA.Erdos1052Z11TwelveNinthCorePrimes (ninthCorePrimes prime_of_mem_ninthCorePrimes)
open private eight_below_ninth from Erdos1052Z11TwelveNinthSupplyingCases
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- The ninth-prime list includes both kinds of successor support. -/
def twelveNinthCandidates (b : ℕ) : Finset ℕ :=
  ninthCoreCandidates b ∪ (ninthSourcePairs b).image Prod.snd

theorem twelve_ninth_candidate_counts :
    (twelveNinthCandidates 57541523965341613).card = 475 ∧
      (twelveNinthCandidates 57541523968855453).card = 459 := by
  constructor <;> decide +kernel

/-- Every member of the combined list is prime. -/
theorem prime_of_mem_twelveNinthCandidates {b y : ℕ} (hb : b ∈ partners)
    (hy : y ∈ twelveNinthCandidates b) : y.Prime := by
  rcases Finset.mem_union.mp hy with hCore | hImage
  · have hCover : ∀ b ∈ partners, ninthCoreCandidates b ⊆ ninthCorePrimes := by
      decide +kernel
    exact prime_of_mem_ninthCorePrimes (hCover b hb hCore)
  · obtain ⟨⟨d, p⟩, hPair, rfl⟩ := Finset.mem_image.mp hImage
    exact ninth_source_pair_primality hb hPair

/-- The eighth candidate list supplies a lower bound for the ninth core sieve. -/
theorem ninth_core_floor_le_of_eighth {b w : ℕ} (hb : b ∈ partners)
    (hw : w ∈ twelveEighthCandidates b) : ninthCoreFloor b ≤ w := by
  have hCover : ∀ b ∈ partners, ∀ w ∈ twelveEighthCandidates b, ninthCoreFloor b ≤ w := by
    decide +kernel
  exact hCover b hb w hw

/-- Classify a ninth exterior with the verified support and ordered-prefix data. -/
theorem twelve_ninth_candidate_of_support {m e b w y : ℕ} {P U : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hyP : y ∈ P) (hyOut : y ∉ coreWith2179742219647188991 b)
    (hCatalog : U ⊆ ninthEarlierCandidates b)
    (hwList : w ∈ twelveEighthCandidates b) (hwy : w < y)
    (hyHi : y < 13400000000000000000000000000)
    (hShape : ∀ d ∈ U, d ∣ y + 1 →
      ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d)
    (hCoreSupport : (∀ d ∈ U, ¬ d ∣ y + 1) →
      ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ coreWith2179742219647188991 b) :
    y ∈ twelveNinthCandidates b ∧
      (y ∈ ninthCoreCandidates b ∨ ∃ d ∈ U, (d, y) ∈ ninthSourcePairs b) := by
  have hyPr := (hP y hyP).1
  by_cases hSource : ∃ d ∈ U, d ∣ y + 1
  · obtain ⟨d, hd, hDiv⟩ := hSource
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ := hShape d hd hDiv
    have hPair := ninth_source_cases hb (hCatalog hd) haLo haHi hj hEq hyHi hyPr
    exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d, y), hPair, rfl⟩), Or.inr ⟨d, hd, hPair⟩⟩
  · have hNone : ∀ d ∈ U, ¬ d ∣ y + 1 := fun d hd hDiv => hSource ⟨d, hd, hDiv⟩
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_ninth_multipliers hP E hm4 he4 hb hCoreP hyP hyOut (hCoreSupport hNone) hyHi
    have hyFloor := (ninth_core_floor_le_of_eighth hb hwList).trans_lt hwy
    have hCore := ninth_core_cases hb hd ha hEq hyFloor hyHi hyPr
    exact ⟨Finset.mem_union_left _ hCore, Or.inl hCore⟩

/-- The ninth exterior prime lies in the combined list in either twelve-prime profile. -/
theorem twelve_ninth_candidate_cases_on_n {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 12 → ∃ y ∈ P \ C,
      let U := (P \ C).filter (· < y)
      U.card = 8 ∧ y < 13400000000000000000000000000 ∧ y ∈ twelveNinthCandidates b ∧
        (y ∈ ninthCoreCandidates b ∨ ∃ d ∈ U, (d, y) ∈ ninthSourcePairs b) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 12 → _
  intro hTwelve
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, x, z, Z, _,
    hPair, hrList, hsList, htList, huList, hvList, hwList, _, _, _, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    _, _, _, _, _, _, _, _, hyHi, _, _, _, _, _, _, _, _, hNinth, _, hShape, _, hCoreSupport, _, _⟩ :=
    exact_twelve_exterior_cases h hS hm4 he4 hb hCore hAbsent hTwelve
  obtain ⟨hFilter, hUCard, hCoreSub⟩ :=
    eight_below_ninth hp hq hr hs ht hu hv hw hpq hqr hrs hst htu huv hvw hwy hNinth
  have hyExterior : y ∈ P \ C := Finset.sdiff_subset_sdiff Finset.Subset.rfl hCoreSub hy
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hyExterior
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCatalog := ninth_earlier_of_prefix hb hPair hrList hsList htList huList hvList hwList hrs
  obtain ⟨hY, hCase⟩ :=
    twelve_ninth_candidate_of_support hP E hm4 he4 hb hCoreP hyP hyOut hCatalog hwList hwy hyHi hShape hCoreSupport
  refine ⟨y, hyExterior, ?_⟩
  dsimp only
  rw [hFilter]
  exact ⟨hUCard, hyHi, hY, hCase⟩

end OMA.Erdos1052Z11TwelveNinthCandidateCases
