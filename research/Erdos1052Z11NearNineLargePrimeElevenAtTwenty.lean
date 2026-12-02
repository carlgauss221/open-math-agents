import Erdos1052Z11NearCompositeElevenShortBlockCases
import Erdos1052Z11NearNoSmallCompositeEleven
import Erdos1052Z11CompositeElevenShortBlockSupports
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11MixedDenominatorFourFactorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineLargePrimeElevenAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenShortBlockSupports
  (shortBlockRankExponent composite_eleven_short_block_rank_subset)
open OMA.Erdos1052Z11NearCompositeElevenShortBlockCases
  (core45_near_nine_large_composite_short_block_cases_at_twenty)
open OMA.Erdos1052Z11NearNoSmallCompositeEleven
  (core45_near_no_small_eleven_of_composite_half_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_near_small_product_of_nine_large_at_twenty)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_exterior_prefix)
open OMA.Erdos1052Z11MixedDenominatorFourFactorProduct (mixed_denominator_factor_product_le_of_large_of_card)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 11500000
set_option exponentiation.threshold 5000

private theorem absorbed_rank_weights {r k : ℕ} (hr : r ≤ 8) (hk : k ≤ 4) :
    (2 ^ (r - 1) ≤ 240 ∧ 2 ^ r - 2 ^ (r - k) ≤ 240) ∧
    (r ≤ 6 → k ≤ 2 → 2 ^ (r - 1) ≤ 48 ∧ 2 ^ r - 2 ^ (r - k) ≤ 48) := by
  have rows : ∀ r ∈ Finset.range 9, ∀ k ∈ Finset.range 5,
      (2 ^ (r - 1) ≤ 240 ∧ 2 ^ r - 2 ^ (r - k) ≤ 240) ∧
      (r ≤ 6 → k ≤ 2 → 2 ^ (r - 1) ≤ 48 ∧ 2 ^ r - 2 ^ (r - k) ≤ 48) := by
    decide +kernel
  exact rows r (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr (by omega))

private theorem eleven_exponent_of_absorbed_seed_factors {n b a w : ℕ} {F : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let r := (G \ F).card + 1
    F ⊆ E → (∏ p ∈ F, p) ≤ 11 ^ a → (∏ p ∈ E, p) = Y → (∏ p ∈ S, p) ≤ 10 ^ 310 →
    r ≤ 8 → 2 ^ (r - 1) ≤ w → 2 ^ r - 2 ^ (r - (E \ F).card) ≤ w →
    e ≤ 3 + a + (a + 488) * w := by
  intro P C T S G e Y E r hFE hFP hEP hSP hr hRankLo hRankHi
  let U := S ∪ F
  let Q : ℕ := 11 ^ e
  let L : ℕ := 11 ^ (a + 488)
  let R := ∏ p ∈ C ∪ U, W p
  let D := insert (2 ^ padicValNat 2 n) (insert Q (T \ U))
  have h122 : 122 ∣ 1 + Q := by
    change 122 ∣ 1 + (11 : ℕ) ^ e
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hFG : F ⊆ G := hFE.trans (Finset.filter_subset _ _)
  have hUT : U ⊆ T :=
    Finset.union_subset (Finset.filter_subset _ _) (hFG.trans (Finset.filter_subset _ _))
  have hDis : Disjoint S F := Finset.disjoint_left.mpr fun p hpS hpF =>
    (Finset.mem_filter.mp (hFG hpF)).2.not_ge (Finset.mem_filter.mp hpS).2
  have hUP : (∏ p ∈ U, p) ≤ 10 ^ 310 * 11 ^ a := by
    rw [Finset.prod_union hDis]
    exact Nat.mul_le_mul hSP hFP
  have hSplit : T \ U = G \ F := by
    ext p
    simp only [U, S, G, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp,hNot⟩
      exact ⟨⟨hp, lt_of_not_ge fun hpS => hNot (Or.inl ⟨hp,hpS⟩)⟩, fun hpF => hNot (Or.inr hpF)⟩
    · rintro ⟨⟨hp,hpBig⟩,hNotF⟩
      exact ⟨hp, fun hIn => hIn.elim (fun hSmall => hpBig.not_ge hSmall.2) hNotF⟩
  obtain ⟨hDCard,hDPos,hRNonneg,hRDen,hBalance⟩ :=
    core45_denominator_model_of_exterior_prefix h hS hm4 he4 hb hCore hUT hUP
  change D.card = (T \ U).card + 2 at hDCard
  have hCard : D.card = r + 1 := by simp only [hDCard,hSplit,r]
  change R.den ≤ 10 ^ 194 * (10 ^ 310 * 11 ^ a) at hRDen
  have hQMem : Q ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hQNot : Q ∉ G := by
    intro hp
    have hPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
    change Nat.Prime (11 ^ e) at hPrime
    have hOne := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) hPrime).mp rfl).2
    change e % 4 = 2 at he4
    omega
  have hRest : E \ F ⊆ D.erase Q := by
    intro p hp
    obtain ⟨hpE,hpF⟩ := Finset.mem_sdiff.mp hp
    have hpG := Finset.mem_of_mem_filter _ hpE
    refine Finset.mem_erase.mpr ⟨fun hEq => hQNot (hEq ▸ hpG), ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hSplit.symm ▸ Finset.mem_sdiff.mpr ⟨hpG,hpF⟩))
  have hFactor : Q ≤ 122 * 11 ^ a * ∏ p ∈ E \ F, p := calc
    Q ≤ 1 + Q := Nat.le_add_left _ _
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = 122 * (∏ p ∈ F, p) * ∏ p ∈ E \ F, p := by
      rw [← hEP, ← Finset.prod_sdiff hFE]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFP)
  have hCoeff : 2 * (2 ^ (r + 1) - 1) ≤ 1022 := by
    have hPow : (2 : ℕ) ^ (r + 1) ≤ 512 :=
      Nat.pow_le_pow_right (by decide) (show r + 1 ≤ 9 by omega)
    omega
  have hScale : 2 * (2 ^ (r + 1) - 1) * R.den < L := calc
    _ ≤ 1022 * (10 ^ 194 * (10 ^ 310 * 11 ^ a)) := Nat.mul_le_mul hCoeff hRDen
    _ = (1022 * (10 ^ 194 * 10 ^ 310)) * 11 ^ a := by ac_rfl
    _ < 11 ^ 488 * 11 ^ a := by
      exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = L := by rw [← pow_add, Nat.add_comm 488]
  have hLPos : 0 < L := by dsimp only [L]; positivity
  have hQBound : Q ≤ 11 ^ (3 + a + (a + 488) * w) := by
    by_cases hLarge : L ^ (2 ^ (r - 1)) ≤ Q
    · have hProduct := mixed_denominator_factor_product_le_of_large_of_card
        hCard hQMem hLarge hRest hDPos hRNonneg hScale hBalance
      have hBound : (∏ p ∈ E \ F, p) ≤ L ^ w :=
        hProduct.trans (Nat.pow_le_pow_right hLPos hRankHi)
      calc
        _ ≤ 122 * 11 ^ a * ∏ p ∈ E \ F, p := hFactor
        _ ≤ 11 ^ 3 * 11 ^ a * L ^ w :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hBound
        _ = _ := by simp only [L, ← pow_mul, ← pow_add]
    · calc
        Q ≤ L ^ (2 ^ (r - 1)) := (lt_of_not_ge hLarge).le
        _ ≤ L ^ w := Nat.pow_le_pow_right hLPos hRankLo
        _ = 11 ^ ((a + 488) * w) := by rw [← pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hGt
  exact hQBound.not_gt (Nat.pow_lt_pow_right (by decide) hGt)

/-- In the close profile with nine exteriors above 10^45, at most twenty
exteriors force a prime eleven half-index. -/
theorem core45_near_nine_large_eleven_half_prime_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (n.factorization 11 / 2).Prime := by
  intro P T G hCount hNine
  let e := n.factorization 11
  let t := e / 2
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  change t.Prime
  by_contra hComp
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have htLo := (composite_eleven_half_indices_at_twenty_range t ht).1
  have hEP : (∏ p ∈ E, p) = Y :=
    (core45_near_no_small_eleven_of_composite_half_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine hComp).2
  have hSeedProd : (∏ p ∈ E, p) = seedAt t := by rw [hEP, seedAt, he]
  have hPrime (p : ℕ) (hp : p ∈ E) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  obtain ⟨F,hFE,hFLo,_,hFP⟩ := composite_eleven_short_block_rank_subset hPrime hSeedProd ht
  have hEHi : E.card ≤ 6 :=
    (core45_near_nine_large_composite_short_block_cases_at_twenty
      h hS hm4 he4 hb hCore hc hcD hCount hNine hComp).1.2
  have hSmall := core45_near_small_product_of_nine_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
  have hFG : F ⊆ G := hFE.trans (Finset.filter_subset _ _)
  let r := (G \ F).card + 1
  let k := (E \ F).card
  have hr : r = 9 - F.card + 1 := by dsimp only [r]; rw [Finset.card_sdiff_of_subset hFG,hNine]
  have hk : k = E.card - F.card := Finset.card_sdiff_of_subset hFE
  by_cases hSquare : t ∈ squareHalfIndices
  · have hTwo : 2 ≤ F.card := by simpa only [if_pos hSquare] using hFLo
    have hPow : (∏ p ∈ F, p) ≤ 11 ^ 914 := by
      simpa only [shortBlockRankExponent, if_pos hSquare] using hFP
    have hr8 : r ≤ 8 := by omega
    obtain ⟨⟨hLo,hHi⟩,_⟩ := absorbed_rank_weights hr8 (show k ≤ 4 by omega)
    have hCap : e ≤ 337397 := eleven_exponent_of_absorbed_seed_factors (w := 240)
      h hS hm4 he4 hb hCore hFE hPow hEP hSmall hr8 hLo hHi
    simp only [squareHalfIndices, Finset.mem_insert, Finset.mem_singleton] at hSquare
    omega
  · have hFour : 4 ≤ F.card := by simpa only [if_neg hSquare] using hFLo
    have hr6 : r ≤ 6 := by omega
    have hk2 : k ≤ 2 := by omega
    have hr8 : r ≤ 8 := by omega
    obtain ⟨_,hRanks⟩ := absorbed_rank_weights hr8 (show k ≤ 4 by omega)
    obtain ⟨hLo,hHi⟩ := hRanks hr6 hk2
    by_cases hLow : t ≤ 83000
    · have hPow : (∏ p ∈ F, p) ≤ 11 ^ 1250 := by
        simpa only [shortBlockRankExponent, if_neg hSquare, if_pos hLow] using hFP
      have hCap : e ≤ 84677 := eleven_exponent_of_absorbed_seed_factors (w := 48)
        h hS hm4 he4 hb hCore hFE hPow hEP hSmall hr8 hLo hHi
      omega
    · have hPow : (∏ p ∈ F, p) ≤ 11 ^ 2890 := by
        simpa only [shortBlockRankExponent, if_neg hSquare, if_neg hLow] using hFP
      have hCap : e ≤ 165037 := eleven_exponent_of_absorbed_seed_factors (w := 48)
        h hS hm4 he4 hb hCore hFE hPow hEP hSmall hr8 hLo hHi
      omega

#print axioms eleven_exponent_of_absorbed_seed_factors
#print axioms core45_near_nine_large_eleven_half_prime_at_twenty

end OMA.Erdos1052Z11NearNineLargePrimeElevenAtTwenty
