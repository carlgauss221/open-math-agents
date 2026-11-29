import Erdos1052Z11ExactEightExteriorCuts
import Erdos1052Z11ExcludeExactSixExterior
import Erdos1052Z11FiniteTailWeightBounds
import Erdos1052Z11EightExteriorSixGapSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactEightSeventh

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11EightExteriorBinaryData (eightFifthCandidates eightSixthCandidates)
open OMA.Erdos1052Z11ExactEightExteriorCuts (exact_eight_exterior_cases)
open OMA.Erdos1052Z11ExcludeExactSixExterior (eight_exterior_primes)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FiniteTailWeightBounds (seeded_prefix_tail_ge_two binary_val_add_one_le_85_of_lt)
open OMA.Erdos1052Z11EightExteriorSixGapSieve (six_prefix_gap)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- When exactly eight exterior primes occur in either far profile, the seventh
lies below the cutoff and the binary exponent belongs to a finite interval. -/
theorem exact_eight_seventh_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 8 →
    390 ≤ padicValNat 2 n ∧ padicValNat 2 n ≤ 714 ∧
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), ∃ v w : ℕ,
      P \ insert u (insert t (insert s (insert r (insert q (insert p C))))) = {v, w} ∧
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ eightFifthCandidates b ∧ u ∈ eightSixthCandidates b ∧ fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w % 4 = 1 ∧ v < 50000000000000000000000000 ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ x + 1 → d ∈ C) ∧
      (∀ d ∈ ({p, q, r, s} : Finset ℕ), d ∣ t + 1 → (d, t) ∈ fifthSourcePairs b) ∧
      (∀ d ∈ ({p, q, r, s, t} : Finset ℕ), d ∣ u + 1 → (d, u) ∈ sixthSourcePairs b) ∧
      ((∀ d ∈ ({p, q, r, s, t} : Finset ℕ), ¬ d ∣ u + 1) → u ∈ sixthCoreCandidates b) ∧
      padicValNat 2 n ≤ 631 + padicValNat 2 (v + 1) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 8 → _
  intro hEight
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, w, hTail, hPair, hrList, hsList, htShort,
    huShort, hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hw4, hSupport, htSource, huSource,
    huCore, hmBound⟩ := exact_eight_exterior_cases h hS hm4 he4 hb hCore hAbsent hEight
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  let D4 := insert s (insert r (insert q (insert p C)))
  let D5 := insert t D4
  let D6 := insert u D5
  change P \ D6 = {v, w} at hTail
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD5P : D5 ⊆ P := Finset.insert_subset htP hD4P
  have hD6P : D6 ⊆ P := Finset.insert_subset huP hD5P
  have hTail6 : (P \ D6).card = 2 := by
    rw [hTail, Finset.card_insert_of_notMem (show v ∉ ({w} : Finset ℕ) by simpa using hvw.ne),
      Finset.card_singleton]
  have hMin6 : ∀ x ∈ P \ D6, v ≤ x := by
    intro x hx
    rw [hTail] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact hvw.le
  have hProd6 : (∏ x ∈ D6, W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u := by
    dsimp only [D6, D5, D4]
    rw [Finset.prod_insert huOut, Finset.prod_insert htOut, Finset.prod_insert hsOut,
      Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
    ring
  have hSeedProd : seedRatio 382 78 * (∏ x ∈ D6, W x) =
      seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u := by
    rw [hProd6]
    ring
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have hAbundance := abundance_eq_of_balance hP E
  let U := ({p, q, r, s, t, u} : Finset ℕ)
  have hUP : U ⊆ P := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpP
    · exact hqP
    · exact hrP
    · exact hsP
    · exact htP
    · exact huP
  obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
  have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
  have hDisjoint (d : ℕ) (hd : d ∈ free b) :
      ∀ x ∈ U, ∀ y ∈ U, d ∣ x + 1 → d ∣ y + 1 → x = y := by
    obtain ⟨hdPrime, hd2⟩ := hP d (hCoreP (hFree hd))
    have hd11 : d ≠ 11 := fun eq => hNoEleven (eq ▸ hd)
    intro x hx y hy hxDiv hyDiv
    exact hUnique d hdPrime hd2 (by simpa using hd11) x (hUP hx) y (hUP hy) hxDiv hyDiv
  have hGap6 : seedRatio 382 78 * (∏ x ∈ D6, W x) ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
    have hCases := six_prefix_gap hb hPair hrList hsList htShort huShort hsFloor hqr hrs hst htu hDisjoint
    rw [← hProd6, ← hSeedProd] at hCases
    exact hCases.resolve_left (not_le_of_gt (core_prod_lt_two hP E hD6P))
  have hvHi : v < 50000000000000000000000000 := by
    by_contra hNot
    have hLarge : ∀ x ∈ P \ D6, 50000000000000000000000000 ≤ x :=
      fun x hx => (Nat.le_of_not_gt hNot).trans (hMin6 x hx)
    have hLow := seeded_prefix_tail_ge_two hm he hD6P hTail6 hLarge (by decide) hAbundance
    have hNumeric : ((2 : ℚ) - 9 / 10 ^ 26) * W 50000000000000000000000000 ^ 2 < 2 := by
      decide +kernel
    have hHigh := (mul_le_mul_of_nonneg_right hGap6 (sq_nonneg (W 50000000000000000000000000))).trans_lt hNumeric
    exact (not_lt_of_ge hLow) hHigh
  have hvVal := binary_val_add_one_le_85_of_lt hvHi
  have hmHi : padicValNat 2 n ≤ 714 := by omega
  obtain ⟨_, hmLo⟩ := eight_exterior_primes h hS hm4 he4 hb hCore hAbsent
  exact ⟨hmLo, hmHi, p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, w, hTail, hPair, hrList,
    hsList, htShort, huShort, hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hw4, hvHi, hSupport,
    htSource, huSource, huCore, hmBound⟩

end OMA.Erdos1052Z11ExactEightSeventh
