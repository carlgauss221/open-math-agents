import Erdos1052Z11CompositeElevenExponentCasesAtTwenty
import Erdos1052Z11EightLargeCompositeBinaryCaps
import Erdos1052Z11NineLargeCompositeBinaryConstants
import Erdos1052Z11SevenLargeNonseedWeightRank
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeElevenBinaryCapsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenRankedSupportAtTwenty (core45_composite_eleven_ranked_support_at_twenty)
open OMA.Erdos1052Z11CompositeElevenExponentCasesAtTwenty (core45_composite_eleven_exponent_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenExponentConstantsAtTwenty
  (compositeElevenSmallExponent compositeElevenRankScale)
open OMA.Erdos1052Z11EightLargeCompositeBinaryCaps
open OMA.Erdos1052Z11NineLargeCompositeBinaryConstants
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_near_small_product_of_nine_large_at_twenty)
open OMA.Erdos1052Z11SevenLargeNonseedWeightRank (core45_nonseed_binary_lt_of_weighted_ranks_of_depth)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 205000

private theorem nine_large_binary_cap_of_small_product {n b : ℕ} (close : Bool)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    G.card = 9 → S.card = 11 → B.card + E.card + N.card = 9 →
    2 ≤ B.card → 3 ≤ E.card → 1 ≤ N.card → 160058 ≤ e →
    (∏ p ∈ S, p) ≤ 10 ^ compositeElevenSmallExponent close 9 →
    m ≤ nineLargeCompositeBinaryCap close E.card := by
  intro P T S G m e B E N hNine hSize hPart hBLo hELo hNLo heLo hSmallProd
  let M : ℕ := 10 ^ compositeElevenSmallExponent close 9
  let L := compositeElevenRankScale close 9
  let j := N.card
  let k := B.card - 1
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let cut := nineLargeCompositeBinaryCut close j B.card
  have hSum : j + B.card ≤ 6 := by dsimp only [j]; omega
  obtain ⟨hScale, hSmall, hEleven, hTwo, hCutLo, hFull, hRest, hOffsetFull, hOffsetRest, hBlock, hMod⟩ :=
    nine_large_composite_binary_parameters close (show 1 ≤ j from hNLo) hBLo hSum
  have hPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hWeight : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ nineLargeCompositeBinarySmallWeight close :=
    small_successor_sum_le (size := 11) hSize.le hPos hSmallProd hSmall
  have hKProd : (∏ p ∈ K, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => hPos p hp)).trans hSmallProd
  have hQ : L ^ 32 ≤ (11 : ℕ) ^ e :=
    hEleven.trans (Nat.pow_le_pow_right (by decide) heLo)
  have hBCount : B.card ≤ k + 1 := by dsimp only [k]; omega
  have hCut : m < cut := core45_nonseed_binary_lt_of_weighted_ranks_of_depth
    (d := 6) (M := M) (L := L) (k := k) (j := j) (smallSeedBound := M)
    h hS hm4 he4 hb hCore hNine rfl hBCount hSmallProd hKProd hWeight
    hScale hQ hTwo hCutLo hFull hRest hOffsetFull hOffsetRest hBlock
  change m % 4 = 2 at hm4
  change cut % 4 = 2 at hMod
  have hm : m ≤ cut - 4 := by omega
  exact hm.trans (nine_large_composite_binary_cap_le close hNLo hBLo hELo hPart)

/-- At nine large exteriors and a composite eleven half-index, the number
of large eleven factors bounds the binary exponent. -/
theorem core45_nine_large_composite_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 9 → ¬ t.Prime →
      padicValNat 2 n ≤ nineLargeCompositeBinaryCap true E.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → padicValNat 2 n ≤ nineLargeCompositeBinaryCap false E.card) := by
  intro P T G t E hCount hNine hComp
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  have ht := (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have htLo : 80029 ≤ t := (composite_eleven_half_indices_at_twenty_range t ht).1
  have heLo : 160058 ≤ e := by dsimp only [t, e] at htLo ⊢; omega
  have hEightLo : 8 ≤ G.card := by omega
  have hELo : 3 ≤ E.card :=
    (core45_composite_eleven_ranked_support_at_twenty h hS hm4 he4 hb hCore hCount hEightLo hComp).1
  obtain ⟨_, _, hPart, hBLo, _, hNLo⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hPart
  obtain ⟨_, _, hSSize, _, hRawFarProd⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSSize
  rw [hNine] at hSSize hPart
  have hFarProd (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : (∏ p ∈ S, p) ≤ 10 ^ 295 := by
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250) := hRawFarProd hAbsent
    rw [hNine] at hProd
    exact hProd
  have hGeneralProd : (∏ p ∈ S, p) ≤ 10 ^ 310 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      exact core45_near_small_product_of_nine_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
    · exact (hFarProd fun c hc hcD => hClose ⟨c, hc, hcD⟩).trans
        (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨nine_large_binary_cap_of_small_product true
      h hS hm4 he4 hb hCore hNine hSSize hPart hBLo hELo hNLo heLo hGeneralProd,
    fun hAbsent => nine_large_binary_cap_of_small_product false
      h hS hm4 he4 hb hCore hNine hSSize hPart hBLo hELo hNLo heLo (hFarProd hAbsent)⟩

/-- Binary exponent caps for composite eleven half-indices at twenty
exteriors, indexed by the two large-prime counts. -/
def compositeElevenBinaryCap (close : Bool) (g s : ℕ) : ℕ :=
  if g = 8 then eightLargeCompositeBinaryCap close s else nineLargeCompositeBinaryCap close s

/-- Both profiles with a composite eleven half-index satisfy the binary
cap for their number of large eleven-seed factors. -/
theorem core45_composite_eleven_binary_caps_at_twenty {n b : ℕ}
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
      padicValNat 2 n ≤ compositeElevenBinaryCap true G.card E.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → padicValNat 2 n ≤ compositeElevenBinaryCap false G.card E.card) := by
  intro P T G t E hCount hSevenLo hComp
  have hCases : G.card = 8 ∨ G.card = 9 :=
    (core45_composite_eleven_exponent_cases_at_twenty h hS hm4 he4 hb hCore hCount hSevenLo hComp).1
  rcases hCases with hEight | hNine
  · rw [hEight]
    exact core45_eight_large_composite_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hEight hComp
  · rw [hNine]
    exact core45_nine_large_composite_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hNine hComp

#print axioms core45_nine_large_composite_binary_caps_at_twenty
#print axioms core45_composite_eleven_binary_caps_at_twenty

end OMA.Erdos1052Z11CompositeElevenBinaryCapsAtTwenty
