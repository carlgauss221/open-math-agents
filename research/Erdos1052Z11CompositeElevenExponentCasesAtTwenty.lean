import Erdos1052Z11CompositeElevenExponentConstantsAtTwenty
import Erdos1052Z11CompositeElevenRankedSupportAtTwenty
import Erdos1052Z11SevenLargeExponentBoundsAtTwenty
import Erdos1052Z11Core45BetterBoundsAtTwenty

namespace OMA.Erdos1052Z11CompositeElevenExponentCasesAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenRankedSupportAtTwenty
open OMA.Erdos1052Z11CompositeElevenLargeSupportAtTwenty
open OMA.Erdos1052Z11CompositeElevenExponentConstantsAtTwenty
open OMA.Erdos1052Z11EightLargeElevenPowerBound (core45_eleven_power_bound_of_remaining_large_factors)
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_at_most_nine_large_at_twenty)
open OMA.Erdos1052Z11SevenLargeExponentBoundsAtTwenty (core45_seven_large_at_twenty_exponent_bounds)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_near_small_product_of_nine_large_at_twenty)

set_option maxRecDepth 22000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 500000

private def selectedFactorCount (t : ℕ) : ℕ := if t ∈ squareHalfIndices then 1 else 2

/-- Candidate composite half-indices after bounding the factors of the
eleven seed outside the short seed blocks. The parameter `close` selects
the general cap when true and the far-profile cap when false. -/
def compositeElevenCasesAtTwenty (close : Bool) (g eCount : ℕ) : Finset ℕ :=
  compositeElevenHalfIndicesAtTwenty.filter fun t =>
    2 * t ≤ compositeElevenExponentCap close g (eCount - selectedFactorCount t)

/-- The two finite lists at eight large exteriors are independent of the
close prime. -/
theorem composite_eleven_cases_of_eight_large (close : Bool) :
    compositeElevenCasesAtTwenty close 8 4 = {80029, 80867, 81253, 86657, 96073} ∧
    compositeElevenCasesAtTwenty close 8 5 = {80029, 80867, 81253, 86657, 96073, 115937} := by
  cases close <;> decide +kernel

/-- Counts of the candidates in order of three through six large
eleven-seed factors, for nine large exteriors. -/
theorem composite_eleven_case_counts_of_nine_large (close : Bool) :
    ([3, 4, 5, 6].map fun j => (compositeElevenCasesAtTwenty close 9 j).card) =
      (if close then [9, 16, 20, 23] else [8, 14, 20, 21]) := by
  cases close <;> decide +kernel

private theorem composite_eleven_exponent_le_of_product {n b k : ℕ} {F : Finset ℕ} (close : Bool)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    (G.card = 8 ∧ 2 ≤ k ∧ k ≤ 3) ∨ (G.card = 9 ∧ 1 ≤ k ∧ k ≤ 5) →
    F ⊆ E → (E \ F).card = k → (∏ p ∈ F, p) ≤ 10 ^ 3010 →
    (∏ p ∈ S, p) ≤ 10 ^ compositeElevenSmallExponent close G.card →
    e ≤ compositeElevenExponentCap close G.card k := by
  intro P T S G e E hDomain hFE hk hFProd hSProd
  let M : ℕ := 10 ^ compositeElevenSmallExponent close G.card
  let L := compositeElevenRankScale close G.card
  let cap := compositeElevenExponentCap close G.card k
  obtain ⟨hScale, hCapMod, hLowerRank, hUpperRank⟩ := composite_eleven_exponent_parameters close hDomain
  have hQ : 11 ^ e ≤ L ^ (2 ^ G.card) ∨
      11 ^ e ≤ 122 * M * 10 ^ 3010 * L ^ (2 ^ (G.card + 1) - 2 ^ (G.card + 1 - k)) := by
    have hPower := core45_eleven_power_bound_of_remaining_large_factors
      (M := M) (K := 10 ^ 3010) (L := L) (r := G.card + 1) (F := F)
      h hS hm4 he4 hb hCore rfl hFE hFProd hSProd hScale
    change 11 ^ e ≤ L ^ (2 ^ (G.card + 1 - 1)) ∨
      11 ^ e ≤ 122 * M * 10 ^ 3010 *
        L ^ (2 ^ (G.card + 1) - 2 ^ (G.card + 1 - (E \ F).card)) at hPower
    simpa only [Nat.add_sub_cancel, hk] using hPower
  change cap % 4 = 2 at hCapMod
  change e % 4 = 2 at he4
  change e ≤ cap
  have hPowLt : 11 ^ e < 11 ^ (cap + 4) :=
    hQ.elim (fun hLo => hLo.trans_lt hLowerRank) (fun hHi => hHi.trans_lt hUpperRank)
  by_contra! hGt
  exact hPowLt.not_ge (Nat.pow_le_pow_right (by decide) (show cap + 4 ≤ e by omega))

/-- With at most twenty exteriors and at least seven above 10^45, a
composite eleven half-index has eight or nine large exteriors. Its
candidate list depends on the count of large eleven-seed factors. -/
theorem core45_composite_eleven_exponent_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → 7 ≤ G.card → ¬ t.Prime →
      (G.card = 8 ∨ G.card = 9) ∧
        t ∈ compositeElevenCasesAtTwenty true G.card E.card ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → t ∈ compositeElevenCasesAtTwenty false G.card E.card) := by
  intro P T G t E hCount hSevenLo hComp
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let e := n.factorization 11
  let k := E.card - selectedFactorCount t
  have heDouble : 2 * t = e := by dsimp only [t, e]; omega
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have htLo := (composite_eleven_half_indices_at_twenty_range t ht).1
  have hGHi : G.card ≤ 9 := core45_at_most_nine_large_at_twenty h hS hm4 he4 hb hCore hCount
  have hEightLo : 8 ≤ G.card := by
    by_contra! hBelow
    have hSeven : G.card = 7 := by omega
    have heHi : e ≤ 139358 :=
      (core45_seven_large_at_twenty_exponent_bounds h hS hm4 he4 hb hCore hCount hSeven).2.1
    omega
  have hProfiles : G.card = 8 ∨ G.card = 9 := by omega
  obtain ⟨hELo, hELoEight⟩ :=
    core45_composite_eleven_ranked_support_at_twenty h hS hm4 he4 hb hCore hCount hEightLo hComp
  change 3 ≤ E.card at hELo
  change G.card = 8 → 4 ≤ E.card at hELoEight
  obtain ⟨_, _, hTotal, hB, _, hN⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  change _ + E.card + _ = G.card at hTotal
  have hEHi : E.card ≤ G.card - 3 := by omega
  obtain ⟨F, hFE, hFCard, hFProd⟩ :=
    core45_composite_eleven_small_factor_subset_le_3010_at_twenty
      h hS hm4 he4 hb hCore hCount hEightLo hComp
  change F ⊆ E at hFE
  change F.card = selectedFactorCount t at hFCard
  have hk : (E \ F).card = k := by
    rw [Finset.card_sdiff_of_subset hFE, hFCard]
  have hDomain : (G.card = 8 ∧ 2 ≤ k ∧ k ≤ 3) ∨ (G.card = 9 ∧ 1 ≤ k ∧ k ≤ 5) := by
    rcases hProfiles with hEight | hNine
    · have hFour := hELoEight hEight
      have htCases :=
        (core45_eight_large_composite_eleven_cases_at_twenty h hS hm4 he4 hb hCore hCount hEight hComp).2.1
      change t ∈ ({80029, 80867, 81253, 86657, 96073, 115937, 124871} : Finset ℕ) at htCases
      have hNotSquare : t ∉ squareHalfIndices := by
        simp only [squareHalfIndices, Finset.mem_insert, Finset.mem_singleton] at htCases ⊢
        omega
      have hK : k = E.card - 2 := by simp only [k, selectedFactorCount, if_neg hNotSquare]
      exact Or.inl ⟨hEight, by omega, by omega⟩
    · have hK : k = E.card - (if t ∈ squareHalfIndices then 1 else 2) := rfl
      have hKRange : 1 ≤ k ∧ k ≤ 5 := by rw [hK]; split <;> omega
      exact Or.inr ⟨hNine, hKRange⟩
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
      (∏ p ∈ S, p) ≤ 10 ^ compositeElevenSmallExponent false G.card := by
    rcases hProfiles with hEight | hNine
    · obtain ⟨_, _, _, _, _, _, _, _, _, hProd⟩ :=
        core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hEight
      rw [hEight]
      exact hProd hAbsent
    · obtain ⟨_, _, _, _, hProd⟩ :=
        core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
      have hSmall : (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250) := hProd hAbsent
      rw [hNine] at hSmall ⊢
      exact hSmall
  have hGeneral : (∏ p ∈ S, p) ≤ 10 ^ compositeElevenSmallExponent true G.card := by
    rcases hProfiles with hEight | hNine
    · obtain ⟨_, _, _, _, _, _, _, _, hProd, _⟩ :=
        core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hEight
      rw [hEight]
      exact hProd
    · by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
      · obtain ⟨c, hc, hcD⟩ := hClose
        rw [hNine]
        exact core45_near_small_product_of_nine_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
      · have hSmall := hFar fun c hc hcD => hClose ⟨c, hc, hcD⟩
        rw [hNine] at hSmall ⊢
        exact hSmall.trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hCase (close : Bool) (hProd : (∏ p ∈ S, p) ≤ 10 ^ compositeElevenSmallExponent close G.card) :
      t ∈ compositeElevenCasesAtTwenty close G.card E.card := by
    have hCap : e ≤ compositeElevenExponentCap close G.card k :=
      composite_eleven_exponent_le_of_product close h hS hm4 he4 hb hCore hDomain hFE hk hFProd hProd
    exact Finset.mem_filter.mpr ⟨ht, heDouble.trans_le hCap⟩
  exact ⟨hProfiles, hCase true hGeneral, fun hAbsent => hCase false (hFar hAbsent)⟩

#print axioms composite_eleven_cases_of_eight_large
#print axioms composite_eleven_case_counts_of_nine_large
#print axioms core45_composite_eleven_exponent_cases_at_twenty

end OMA.Erdos1052Z11CompositeElevenExponentCasesAtTwenty
