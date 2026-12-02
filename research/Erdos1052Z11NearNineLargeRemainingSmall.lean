import Erdos1052Z11NearExcludeTenLargeAtTwenty
import Erdos1052Z11NearTenLargeGapAtTwenty
import Erdos1052Z11NearLastSmallSeedSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineLargeRemainingSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_near_twenty_effective_tail_cap)
open OMA.Erdos1052Z11NearEightLargeActualNinth (core45_near_actual_ninth_of_tail_cap)
open OMA.Erdos1052Z11NearEightLargeClosureOfChecks (near_contradiction_of_checked_ninth)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (near_eight_large_profiles_checked)
open OMA.Erdos1052Z11NearTenLargeGapAtTwenty (core45_large_weight_product_le_at_twenty)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45

set_option maxRecDepth 24000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 6000

private def tailBound : ℚ :=
  seedRatio 5006 382 * (W (10 ^ 45) ^ 7 * W (10 ^ 120) ^ 2)

private theorem interval_of_abundance {x : ℕ} {R F : ℚ}
    (hx : 0 < x) (hR : 0 ≤ R) (hBefore : (16 : ℚ) / 10 ^ 45 ≤ 2 - R)
    (hAfter : R * W x < 2) (hBalance : F * (R * W x) = 2) (hTail : F ≤ tailBound) :
    x ≤ 10 ^ 45 - 36 ∧
      R / (2 - R) < (x : ℚ) ∧ (x : ℚ) < R / (2 - R - (14 : ℚ) / 10 ^ 45) := by
  have hWNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hKNonneg : 0 ≤ tailBound :=
    mul_nonneg (seedRatio_nonneg _ _) (mul_nonneg (pow_nonneg (hWNonneg _) _) (pow_nonneg (hWNonneg _) _))
  have hRWNonneg : 0 ≤ R * W x := mul_nonneg hR (hWNonneg x)
  have hRBound : R ≤ 2 - (16 : ℚ) / 10 ^ 45 := by linarith only [hBefore]
  have hCut : x ≤ 10 ^ 45 - 36 := by
    by_contra! hLarge
    have hFloor : 10 ^ 45 - 35 ≤ x := by omega
    have hWeight : W x ≤ W (10 ^ 45 - 35) := weight_antitone_of_pos (by decide) hFloor
    have hProd : R * W x ≤ (2 - (16 : ℚ) / 10 ^ 45) * W (10 ^ 45 - 35) :=
      mul_le_mul hRBound hWeight (hWNonneg x) (hR.trans hRBound)
    have hNumeric : tailBound * ((2 - (16 : ℚ) / 10 ^ 45) * W (10 ^ 45 - 35)) < 2 :=
      by decide +kernel
    exact ((mul_le_mul hTail hProd hRWNonneg hKNonneg).trans_lt hNumeric).ne hBalance
  have hAfterGap : 2 - R * W x < (14 : ℚ) / 10 ^ 45 := by
    by_contra! hGap
    have hUpper : R * W x ≤ 2 - (14 : ℚ) / 10 ^ 45 := by linarith only [hGap]
    have hNumeric : tailBound * (2 - (14 : ℚ) / 10 ^ 45) < 2 := by decide +kernel
    exact ((mul_le_mul hTail hUpper hRWNonneg hKNonneg).trans_lt hNumeric).ne hBalance
  have hxQ : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hxWeight : W x = ((x : ℚ) + 1) / (x : ℚ) := by
    rw [W, add_div, div_self hxQ.ne']
  have hDen : (0 : ℚ) < 2 - R := (by decide +kernel : 0 < (16 : ℚ) / 10 ^ 45).trans_le hBefore
  have hDen' : (0 : ℚ) < 2 - R - (14 : ℚ) / 10 ^ 45 :=
    sub_pos.mpr ((by decide +kernel : (14 : ℚ) / 10 ^ 45 < 16 / 10 ^ 45).trans_le hBefore)
  have hBelow : R * ((x : ℚ) + 1) < 2 * (x : ℚ) := by
    apply (div_lt_iff₀ hxQ).mp
    simpa only [hxWeight, mul_div_assoc] using hAfter
  have hAfterLo : 2 - (14 : ℚ) / 10 ^ 45 < R * W x := by linarith only [hAfterGap]
  have hAbove : (2 - (14 : ℚ) / 10 ^ 45) * (x : ℚ) < R * ((x : ℚ) + 1) := by
    apply (lt_div_iff₀ hxQ).mp
    simpa only [hxWeight, mul_div_assoc] using hAfterLo
  exact ⟨hCut, (div_lt_iff₀ hDen).mpr (by nlinarith only [hBelow]),
    (lt_div_iff₀ hDen').mpr (by nlinarith only [hAbove])⟩

/-- The certified close-profile prefix leaves one small exterior prime. Its
abundance interval depends on the prefix, and a seed divisor retains the
previously established successor form. -/
theorem core45_near_remaining_small_at_twenty_of_nine_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → ∃ p q r s t u v w z x : ℕ,
      let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
      let R := ∏ a ∈ C ∪ U, W a
      NearFourteenEightCatalogs b c p q r s t u v w ∧ U ⊆ S ∧ U.card = 10 ∧ c ∈ U ∧
      (∀ a ∈ U, a ∈ closePrimes ∨ a ∈ nearNinePrimeList) ∧
      S \ U = {x} ∧ x.Prime ∧ x ∈ T \ U ∧ (∀ a ∈ T \ U, x ≤ a) ∧
      (16 : ℚ) / 10 ^ 45 ≤ 2 - R ∧ x ≤ 10 ^ 45 - 36 ∧
      R / (2 - R) < (x : ℚ) ∧ (x : ℚ) < R / (2 - R - (14 : ℚ) / 10 ^ 45) ∧
      ((x ∣ 2 ^ padicValNat 2 n + 1 ∨ x ∣ 1 + 11 ^ n.factorization 11) →
        ∃ j ≤ 42, ∃ F ⊆ availableFactors b c ∪ U.erase c,
          (F ∩ U.erase c).card ≤ 2 ∧ x + 1 = 2 * 11 ^ j * ∏ d ∈ F, d) := by
  intro P C T S G hCount hNine
  have hGLo : 6 ≤ G.card := by omega
  obtain ⟨hT, hPart, _, _, _, _⟩ := core45_at_twenty_seed_counts_of_six_large
    h hS hm4 he4 hb hCore hCount hGLo
  change T.card = 20 at hT
  change S.card + G.card = T.card at hPart
  have hSCard : S.card = 11 := by omega
  obtain ⟨hDP, hTail⟩ := core45_near_twenty_effective_tail_cap h hS hb hCore hc hcD hCount hNine.ge
  obtain ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,hDen,hTree,_,hwz,hzAbove,
    _,hzHi,huHi,hwHi,hModV,hModW,hU,hUCard,hcU,hShort,hCatalog,hRatio⟩ :=
    core45_near_actual_ninth_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  have hUS : U ⊆ S := fun a ha => Finset.mem_filter.mpr
    ⟨hU ha, (hShort a ha).le.trans (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45)⟩
  change U.card = 10 at hUCard
  have hRemain : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  obtain ⟨x, hOnly⟩ := Finset.card_eq_one.mp hRemain
  have hxSU : x ∈ S \ U := hOnly.symm ▸ Finset.mem_singleton_self x
  obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hxSU
  obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hxS
  have hxOut : x ∈ T \ U := Finset.mem_sdiff.mpr ⟨hxT, hxU⟩
  have hxMin (a : ℕ) (ha : a ∈ T \ U) : x ≤ a := by
    by_cases haHi : a ≤ 10 ^ 45
    · obtain ⟨haT, haU⟩ := Finset.mem_sdiff.mp ha
      have haS : a ∈ S \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haT,haHi⟩,haU⟩
      rw [hOnly] at haS
      exact (Finset.mem_singleton.mp haS).ge
    · exact hxHi.trans (Nat.le_of_lt (lt_of_not_ge haHi))
  let A := C ∪ U
  let D := insert x A
  let R := ∏ a ∈ A, W a
  obtain ⟨hP, hEq, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
  have hxPrime := (hP x hxP).1
  have hxA : x ∉ A := fun hx => (Finset.mem_union.mp hx).elim hxC hxU
  have hAP : A ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hFull : D ⊆ P := Finset.insert_subset hxP hAP
  have hRem : P \ D = G := by
    ext a
    constructor
    · intro ha
      obtain ⟨haP, haD⟩ := Finset.mem_sdiff.mp ha
      have haC : a ∉ C := fun haC => haD (Finset.mem_insert_of_mem (Finset.mem_union_left _ haC))
      have haU : a ∉ U := fun haU => haD (Finset.mem_insert_of_mem (Finset.mem_union_right _ haU))
      have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨haP,haC⟩
      have haHi : 10 ^ 45 < a := by
        by_contra! haSmall
        have haSU : a ∈ S \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haT,haSmall⟩,haU⟩
        rw [hOnly] at haSU
        exact haD ((Finset.mem_singleton.mp haSU).symm ▸ Finset.mem_insert_self x A)
      exact Finset.mem_filter.mpr ⟨haT,haHi⟩
    · intro ha
      obtain ⟨haT, haHi⟩ := Finset.mem_filter.mp ha
      obtain ⟨haP, haC⟩ := Finset.mem_sdiff.mp haT
      refine Finset.mem_sdiff.mpr ⟨haP, fun haD => ?_⟩
      rcases Finset.mem_insert.mp haD with rfl | haA
      · exact haHi.not_ge hxHi
      · exact (Finset.mem_union.mp haA).elim haC fun haU =>
          haHi.not_ge ((Finset.mem_filter.mp (hUS haU)).2)
  have hProdD : (∏ a ∈ D, W a) = R * W x := by
    rw [Finset.prod_insert hxA, mul_comm]
  have hAfter : R * W x < 2 := hProdD ▸ core_prod_lt_two hP hEq hFull
  have hBefore : (16 : ℚ) / 10 ^ 45 ≤ 2 - R := by
    apply le_of_not_gt
    intro hGap
    change 2 - (∏ a ∈ C ∪ U, W a) < (16 : ℚ) / 10 ^ 45 at hGap
    rw [hRatio] at hGap
    exact near_contradiction_of_checked_ninth (n := n) hb hc (near_eight_large_profiles_checked hb hc)
      hCat hOuter hOrder hDen hTree hwz hzAbove hGap hzHi huHi hwHi hModV hModW
  let m := padicValNat 2 n
  let e := n.factorization 11
  let F := seedRatio m e * ∏ a ∈ G, W a
  have hm : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have he : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  have hGProd := core45_large_weight_product_le_at_twenty
    h hS hm4 he4 hb hCore hCount hGLo (show G.card ≤ 10 by omega)
  change (∏ a ∈ G, W a) ≤ W (10 ^ 45) ^ (G.card - 2) * W (10 ^ 120) ^ 2 at hGProd
  rw [hNine] at hGProd
  have hWeightNonneg (a : ℕ) : 0 ≤ W a := zero_le_one.trans (weight_one a)
  have hF : F ≤ tailBound := mul_le_mul (seedRatio_le hm he) hGProd
    (Finset.prod_nonneg fun a _ => hWeightNonneg a) (seedRatio_nonneg _ _)
  have hBalance : F * (R * W x) = 2 := by
    dsimp only [F]
    rw [← hProdD, ← hRem, mul_assoc, Finset.prod_sdiff hFull, abundance_eq_of_balance hP hEq]
  have hR : 0 ≤ R := Finset.prod_nonneg fun a _ => hWeightNonneg a
  obtain ⟨hxCut,hxLo,hxUp⟩ := interval_of_abundance hxPrime.pos hR hBefore hAfter hBalance hF
  exact ⟨p,q,r,s,t,u,v,w,z,x,hCat,hUS,hUCard,hcU,hCatalog,hOnly,hxPrime,hxOut,hxMin,
    hBefore,hxCut,hxLo,hxUp,
    core45_near_last_small_seed_successor h hS hm4 he4 hb hCore hc hU hcU hxOut hxMin hxHi⟩

#print axioms core45_near_remaining_small_at_twenty_of_nine_large

end OMA.Erdos1052Z11NearNineLargeRemainingSmall
