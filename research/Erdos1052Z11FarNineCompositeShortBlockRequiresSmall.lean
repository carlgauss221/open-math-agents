import Erdos1052Z11FarNineAbsorbedElevenRank
import Erdos1052Z11FarNineShortBlockRankSubset
import Erdos1052Z11FarNineElevenSeedProductBound
import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11NearNineLargePrimeElevenAtTwenty
import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineCompositeShortBlockRequiresSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11CompositeElevenShortBlockSupports (shortBlockRankExponent)
open OMA.Erdos1052Z11FarNineShortBlockRankSubset (short_block_rank_subset_if_small_avoided)
open OMA.Erdos1052Z11FarNineAbsorbedElevenRank (eleven_exponent_of_absorbed_short_factors_far)
open OMA.Erdos1052Z11FarNineElevenSeedProductBound (core45_eleven_seed_le_small_product_mul_large_support)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private absorbed_rank_weights from Erdos1052Z11NearNineLargePrimeElevenAtTwenty
open private short_block_dvd from Erdos1052Z11CompositeElevenShortBlockSupports

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 11500000
set_option exponentiation.threshold 5000

private theorem short_block_indices_odd : ∀ i ∈ compositeElevenShortBlockIndices, Odd i := by
  decide +kernel

/-- A composite half-index in the far nine-large profile requires a small
exterior prime in one of its short eleven blocks. -/
theorem core45_far_nine_composite_requires_small_short_block {n b : ℕ}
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
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 9 → ¬ t.Prime →
      ∃ i ∈ compositeElevenShortBlockIndices, i ∣ t ∧ ∃ p ∈ S, p ∣ seedAt i ∧ p ∣ Y := by
  intro P T S G e t Y hCount hNine hComp
  by_contra hNone
  let E := G.filter (fun p => p ∣ Y)
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by change e % 4 = 2 at he4; dsimp only [t]; omega)
  have hSeed : seedAt t = Y := by rw [seedAt,he]
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have htLo := (composite_eleven_half_indices_at_twenty_range t ht).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAvoid (i : ℕ) (hi : i ∈ compositeElevenShortBlockIndices) (hiDvd : i ∣ t)
      (p : ℕ) (hpT : p ∈ T) (hpSmall : p ≤ 10 ^ 45) : ¬ p ∣ seedAt i := by
    intro hpBlock
    have hFull := hpBlock.trans (short_block_dvd (short_block_indices_odd i hi) htOdd hiDvd)
    rw [hSeed] at hFull
    exact hNone ⟨i,hi,hiDvd,p,Finset.mem_filter.mpr ⟨hpT,hpSmall⟩,hpBlock,hFull⟩
  obtain ⟨F,hFE,hFLo,hFP⟩ := short_block_rank_subset_if_small_avoided
    hPrime (hSeed.symm ▸ hYDvd) ht hAvoid
  change F ⊆ G.filter (fun p => p ∣ seedAt t) at hFE
  rw [hSeed] at hFE
  change F ⊆ E at hFE
  obtain ⟨_,_,_,_,hFar⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  have hSmall := hFar hAbsent
  change (∏ p ∈ S, p) ≤ (10 : ℕ) ^ (45 * (10 - G.card) + 250) at hSmall
  rw [hNine] at hSmall
  have hProdS : (∏ p ∈ S, p) ≤ 10 ^ 295 := hSmall
  have hYBound : Y ≤ 10 ^ 295 * (∏ p ∈ E, p) :=
    (core45_eleven_seed_le_small_product_mul_large_support h hS hm4 he4 hb hCore).trans
      (Nat.mul_le_mul_right _ hProdS)
  obtain ⟨_,_,hPart,hB,_,hN⟩ := core45_at_twenty_seed_counts_of_six_large
    h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change _ + E.card + _ = G.card at hPart
  have hEHi : E.card ≤ 6 := by omega
  have hFG : F ⊆ G := hFE.trans (Finset.filter_subset _ _)
  let r := (G \ F).card + 1
  let k := (E \ F).card
  have hr : r = 9 - F.card + 1 := by dsimp only [r]; rw [Finset.card_sdiff_of_subset hFG,hNine]
  have hk : k = E.card - F.card := Finset.card_sdiff_of_subset hFE
  by_cases hSquare : t ∈ squareHalfIndices
  · have hTwo : 2 ≤ F.card := by simpa only [if_pos hSquare] using hFLo
    have hPow : (∏ p ∈ F, p) ≤ 11 ^ 914 := by
      simpa only [shortBlockRankExponent,if_pos hSquare] using hFP
    have hr8 : r ≤ 8 := by omega
    obtain ⟨⟨hLo,hHi⟩,_⟩ := absorbed_rank_weights hr8 (show k ≤ 4 by omega)
    have hCap : e ≤ 334081 := eleven_exponent_of_absorbed_short_factors_far (w := 240)
      h hS hm4 he4 hb hCore hFE hPow hYBound hProdS hr8 hLo hHi
    simp only [squareHalfIndices,Finset.mem_insert,Finset.mem_singleton] at hSquare
    omega
  · have hFour : 4 ≤ F.card := by simpa only [if_neg hSquare] using hFLo
    have hr6 : r ≤ 6 := by omega
    have hk2 : k ≤ 2 := by omega
    have hr8 : r ≤ 8 := by omega
    obtain ⟨_,hRanks⟩ := absorbed_rank_weights hr8 (show k ≤ 4 by omega)
    obtain ⟨hLo,hHi⟩ := hRanks hr6 hk2
    by_cases hLow : t ≤ 83000
    · have hPow : (∏ p ∈ F, p) ≤ 11 ^ 1250 := by
        simpa only [shortBlockRankExponent,if_neg hSquare,if_pos hLow] using hFP
      have hCap : e ≤ 84241 := eleven_exponent_of_absorbed_short_factors_far (w := 48)
        h hS hm4 he4 hb hCore hFE hPow hYBound hProdS hr8 hLo hHi
      omega
    · have hPow : (∏ p ∈ F, p) ≤ 11 ^ 2890 := by
        simpa only [shortBlockRankExponent,if_neg hSquare,if_neg hLow] using hFP
      have hCap : e ≤ 164601 := eleven_exponent_of_absorbed_short_factors_far (w := 48)
        h hS hm4 he4 hb hCore hFE hPow hYBound hProdS hr8 hLo hHi
      omega

#print axioms core45_far_nine_composite_requires_small_short_block

end OMA.Erdos1052Z11FarNineCompositeShortBlockRequiresSmall
