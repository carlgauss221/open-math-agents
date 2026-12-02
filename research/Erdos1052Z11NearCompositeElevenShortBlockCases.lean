import Erdos1052Z11NearNoSmallCompositeEleven
import Erdos1052Z11CompositeElevenShortBlockSupports
import Erdos1052Z11CompositeElevenBinaryCapsAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearCompositeElevenShortBlockCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenShortBlockSupports (composite_eleven_short_block_factor_subset)
open OMA.Erdos1052Z11NearNoSmallCompositeEleven
  (core45_near_no_small_eleven_of_composite_half_at_twenty)
open OMA.Erdos1052Z11CompositeElevenExponentConstantsAtTwenty
  (compositeElevenSmallExponent compositeElevenExponentCap)
open OMA.Erdos1052Z11CompositeElevenBinaryCapsAtTwenty (core45_nine_large_composite_binary_caps_at_twenty)
open OMA.Erdos1052Z11NineLargeCompositeBinaryConstants (nineLargeCompositeBinaryCap)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_near_small_product_of_nine_large_at_twenty)
open private composite_eleven_exponent_le_of_product from Erdos1052Z11CompositeElevenExponentCasesAtTwenty

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- Composite eleven half-indices allowed by the count of large seed factors
in the close nine-large profile. -/
def nearCompositeElevenShortBlockCases (s : ℕ) : Finset ℕ :=
  compositeElevenHalfIndicesAtTwenty.filter fun t =>
    2 * t ≤ compositeElevenExponentCap true 9 (s - (if t ∈ squareHalfIndices then 2 else 4))

/-- The finite case lists for three through six large eleven-seed factors. -/
theorem near_composite_eleven_short_block_case_lists :
    nearCompositeElevenShortBlockCases 3 = ∅ ∧
    nearCompositeElevenShortBlockCases 4 = {175561, 177241} ∧
    nearCompositeElevenShortBlockCases 5 =
      {80029, 80867, 81253, 86657, 96073, 115937, 124871, 175561, 177241, 208849} ∧
    nearCompositeElevenShortBlockCases 6 =
      {80029, 80867, 81253, 86657, 96073, 115937, 124871, 150317,
       151891, 157193, 175561, 177241, 182023, 183929, 188131, 208849} := by
  decide +kernel

private theorem near_short_block_exponent_cap_mono {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
    compositeElevenExponentCap true 9 a ≤ compositeElevenExponentCap true 9 b := by
  have rows : ∀ i ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ),
      i ≤ j → compositeElevenExponentCap true 9 i ≤ compositeElevenExponentCap true 9 j := by
    decide +kernel
  exact rows a (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    b (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hab

private theorem near_short_block_bounds_table :
    ∀ s ∈ ({4, 5, 6} : Finset ℕ), ∀ t ∈ nearCompositeElevenShortBlockCases s,
      2 * t ≤ 417698 ∧ nineLargeCompositeBinaryCap true s ≤ 190926 ∧
      (t ∉ squareHalfIndices → 2 * t ≤ 377538 ∧ nineLargeCompositeBinaryCap true s ≤ 163946) := by
  decide +kernel

/-- In the close nine-large profile, the number of short seed factors
restricts both exponents and leaves the listed eleven half-indices. -/
theorem core45_near_nine_large_composite_short_block_cases_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let m := padicValNat 2 n
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 9 → ¬ t.Prime →
      (4 ≤ E.card ∧ E.card ≤ 6) ∧ t ∈ nearCompositeElevenShortBlockCases E.card ∧
      e ≤ 417698 ∧ m ≤ 190926 ∧
      (t ∉ squareHalfIndices → 5 ≤ E.card ∧ e ≤ 377538 ∧ m ≤ 163946) := by
  intro P T G e t m E hCount hNine hComp
  have hProduct : (∏ p ∈ E, p) = (1 + 11 ^ e) / 122 :=
    (core45_near_no_small_eleven_of_composite_half_at_twenty
      h hS hm4 he4 hb hCore hc hcD hCount hNine hComp).2
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have hSeedProduct : (∏ p ∈ E, p) = seedAt t := by rw [hProduct, seedAt, he]
  have hPrime (p : ℕ) (hp : p ∈ E) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  obtain ⟨F,hFE,hFLo,hFHi,hFProd⟩ := composite_eleven_short_block_factor_subset hPrime hSeedProduct ht
  obtain ⟨_,_,hPart,hB,_,hN⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change _ + E.card + _ = G.card at hPart
  have hEHi : E.card ≤ 6 := by omega
  let k := (E \ F).card
  let r := if t ∈ squareHalfIndices then 2 else 4
  change r ≤ F.card at hFLo
  have hr : 2 ≤ r := by dsimp only [r]; split <;> decide
  have hk : k = E.card - F.card := Finset.card_sdiff_of_subset hFE
  have hkLo : 1 ≤ k := by omega
  have hkHi : k ≤ E.card - r := by omega
  have hrHi : E.card - r ≤ 4 := by omega
  have hSmall : (∏ p ∈ S, p) ≤ 10 ^ compositeElevenSmallExponent true G.card := by
    rw [hNine]
    exact core45_near_small_product_of_nine_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
  have heCap : e ≤ compositeElevenExponentCap true 9 k := by
    have hCap := composite_eleven_exponent_le_of_product true h hS hm4 he4 hb hCore
      (Or.inr ⟨hNine,hkLo,by omega⟩) hFE (show (E \ F).card = k from rfl) hFProd hSmall
    change e ≤ compositeElevenExponentCap true G.card k at hCap
    rwa [hNine] at hCap
  have hCase : t ∈ nearCompositeElevenShortBlockCases E.card :=
    Finset.mem_filter.mpr ⟨ht, he.trans_le (heCap.trans (near_short_block_exponent_cap_mono hkLo hkHi hrHi))⟩
  have hELo : 4 ≤ E.card := by
    by_contra! hFew
    have hThree : E.card = 3 := by omega
    rw [hThree, near_composite_eleven_short_block_case_lists.1] at hCase
    exact Finset.notMem_empty t hCase
  have hmCap : m ≤ nineLargeCompositeBinaryCap true E.card :=
    (core45_nine_large_composite_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hNine hComp).1
  have hCountMem : E.card ∈ ({4,5,6} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨heHi,hmHi,hNonSquare⟩ := near_short_block_bounds_table _ hCountMem _ hCase
  exact ⟨⟨hELo,hEHi⟩,hCase,he.symm.trans_le heHi,hmCap.trans hmHi,fun hNS => by
    have hrFour : r = 4 := if_neg hNS
    obtain ⟨heNS,hmNS⟩ := hNonSquare hNS
    exact ⟨by omega,he.symm.trans_le heNS,hmCap.trans hmNS⟩⟩

#print axioms near_composite_eleven_short_block_case_lists
#print axioms core45_near_nine_large_composite_short_block_cases_at_twenty

end OMA.Erdos1052Z11NearCompositeElevenShortBlockCases
