import Erdos1052Z11NearExactTwelveSeventhSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512

private theorem successor_shape_with_bounds
    {m e b c x L aCore jCore aSingle jSingle aMixed jMixed fMax coreSlots : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxHi : x < L) (hLCap : L ≤ 7 * 10 ^ 37 + 15)
    (hCoreCardCut : L < 2 * (907039141 : ℕ) ^ (coreSlots + 1))
    (hCoreCuts : L < 2 ^ (aCore + 1) * 1 ∧ L < 2 * 11 ^ (jCore + 1) * 1)
    (hSingleCuts : L < 2 ^ (aSingle + 1) * 41000000000000000000 ∧
      L < 2 * 11 ^ (jSingle + 1) * 41000000000000000000)
    (hMixedCuts : L < 2 ^ (aMixed + 1) * (41000000000000000000 * 907039141) ∧
      L < 2 * 11 ^ (jMixed + 1) * (41000000000000000000 * 907039141))
    (hFactorCut : ∀ f ∈ availableFactors b c, f ≤ L / (2 * 41000000000000000000) → f ≤ fMax) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ aCore ∧ j ≤ jCore ∧ F ⊆ availableFactors b c ∧
      F.card ≤ coreSlots ∧ x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ aSingle ∧ j ≤ jSingle ∧ d ∈ U ∧ x + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ aMixed ∧ j ≤ jMixed ∧ d ∈ U ∧ f ∈ availableFactors b c ∧
      f ≤ fMax ∧ x + 1 = 2 ^ a * 11 ^ j * d * f) := by
  let D := insert c (coreWith2179742219647188991 b)
  let S := availableFactors b c
  obtain ⟨_, hFree, hNoEleven, hCover, hFloor⟩ := available_factors_data hb hc
  have hUP : U ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hU hd)).1
  have hAllP : D ∪ U ⊆ P := Finset.union_subset hD hUP
  have hAllFree : S ∪ U ⊆ D ∪ U := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdU
    · exact Finset.mem_union_left _ (hFree hdS)
    · exact Finset.mem_union_right _ hdU
  have hAllNoEleven : 11 ∉ S ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with hS | hU
    · exact hNoEleven hS
    · have := hUFloor 11 hU
      omega
  have hAllCover : ∀ d ∈ D ∪ U,
      d = 5 ∨ d = 61 ∨ d ∈ S ∪ U ∨ ∃ q ∈ D ∪ U, d ∣ q + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdD | hdU
    · rcases hCover d hdD with hFive | hSixtyOne | hdS | ⟨q, hq, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdS)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdU)))
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxTwo := (hP x hxP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hxMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hxP (show x + 1 < 2 * x by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  have hProdPos : 0 < ∏ d ∈ F, d := Finset.prod_pos fun d hd => (hP d (hAllP (hAllFree (hF hd)))).1.pos
  have hFFloor (d : ℕ) (hd : d ∈ F) : 907039141 ≤ d := by
    rcases Finset.mem_union.mp (hF hd) with hdS | hdU
    · exact hFloor d hdS
    · exact (by decide : 907039141 ≤ 41000000000000000000).trans (hUFloor d hdU)
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ L := hEq ▸ Nat.succ_le_of_lt hxHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * (∏ d ∈ F, d) ≤ L :=
    (Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  have hProdFloor (G : Finset ℕ) (hG : G ⊆ F) :
      (907039141 : ℕ) ^ G.card ≤ ∏ d ∈ G, d := by
    rw [← Finset.prod_const (s := G)]
    exact Finset.prod_le_prod' fun d hd => hFFloor d (hG hd)
  by_cases hEarlier : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hEarlier
    have hdFloor := hUFloor d hdU
    let G := F.erase d
    have hGSub : G ⊆ F := Finset.erase_subset _ _
    have hProdSplit : d * (∏ f ∈ G, f) = ∏ f ∈ F, f :=
      Finset.mul_prod_erase F (fun f => f) hdF
    have hRestBound : 2 * d * (∏ f ∈ G, f) ≤ L := by
      rwa [mul_assoc, hProdSplit]
    have hRestCard : G.card ≤ 1 := by
      by_contra! hLarge
      have hSecondFloor : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
          f ≠ 907039141 → 2147477503 ≤ f := by decide +kernel
      have hNonLeast (f : ℕ) (hf : f ∈ F) (hfNe : f ≠ 907039141) : 2147477503 ≤ f := by
        rcases Finset.mem_union.mp (hF hf) with hfS | hfU
        · exact hSecondFloor b hb c hc f hfS hfNe
        · exact (by decide : 2147477503 ≤ 41000000000000000000).trans (hUFloor f hfU)
      obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.mp hLarge
      have hPair : (907039141 : ℕ) * 2147477503 ≤ f * g := by
        by_cases hfLeast : f = 907039141
        · subst f
          exact Nat.mul_le_mul_left _ (hNonLeast g (hGSub hg) hfg.symm)
        · calc
            _ ≤ g * f := Nat.mul_le_mul (hFFloor g (hGSub hg)) (hNonLeast f (hGSub hf) hfLeast)
            _ = _ := Nat.mul_comm _ _
      have hPairSub : ({f, g} : Finset ℕ) ⊆ G :=
        Finset.insert_subset hf (Finset.singleton_subset_iff.mpr hg)
      have hPairProd : f * g ≤ ∏ q ∈ G, q := calc
        _ = ∏ q ∈ ({f, g} : Finset ℕ), q := (Finset.prod_pair hfg).symm
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hPairSub (fun q _ => Nat.zero_le q)
          (fun q hq _ => (by decide : 1 ≤ 907039141).trans (hFFloor q (hGSub hq)))
      have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (hPair.trans hPairProd)
      have hTooLarge : L < 2 * 41000000000000000000 * (907039141 * 2147477503 : ℕ) :=
        hLCap.trans_lt (by decide +kernel)
      exact hTooLarge.not_ge (hLower.trans hRestBound)
    by_cases hEmpty : G = ∅
    · rw [hEmpty, Finset.prod_empty, mul_one] at hProdSplit
      rw [← hProdSplit] at hEq hBound
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents
        ha hdFloor hBound hSingleCuts.1 hSingleCuts.2
      exact Or.inr (Or.inl ⟨a, j, d, ha, haMax, hjMax, hdU, hEq⟩)
    · let hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨f, hG⟩ := Finset.card_eq_one.mp (hRestCard.antisymm (Finset.card_pos.mpr hNonempty))
      have hfF : f ∈ F := hGSub (hG.symm ▸ Finset.mem_singleton_self f)
      rw [hG, Finset.prod_singleton] at hProdSplit hRestBound
      have hfS : f ∈ S := by
        refine (Finset.mem_union.mp (hF hfF)).resolve_right fun hfU => ?_
        have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (hUFloor f hfU)
        have hTooLarge : L < 2 * 41000000000000000000 * 41000000000000000000 :=
          hLCap.trans_lt (by decide +kernel)
        exact hTooLarge.not_ge (hLower.trans hRestBound)
      have hfSize : f ≤ L / (2 * 41000000000000000000) := by
        have hLower := (Nat.mul_le_mul_right f (Nat.mul_le_mul_left 2 hdFloor)).trans hRestBound
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        simpa only [Nat.mul_comm f (2 * 41000000000000000000)] using hLower
      rw [← hProdSplit] at hEq hBound
      have hMixedFloor := Nat.mul_le_mul hdFloor (hFloor f hfS)
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents
        ha hMixedFloor hBound hMixedCuts.1 hMixedCuts.2
      refine Or.inr (Or.inr ⟨a, j, d, f, ha, haMax, hjMax, hdU, hfS,
        hFactorCut f hfS hfSize, ?_⟩)
      simpa only [Nat.mul_assoc] using hEq
  · have hFCore : F ⊆ S := by
      intro d hd
      exact (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hCard : F.card ≤ coreSlots := by
      by_contra! hLarge
      have hPower : (907039141 : ℕ) ^ (coreSlots + 1) ≤ 907039141 ^ F.card :=
        Nat.pow_le_pow_right (by decide) hLarge
      exact hCoreCardCut.not_ge
        ((Nat.mul_le_mul_left 2 (hPower.trans (hProdFloor F (fun _ hd => hd)))).trans hTwice)
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents
      ha hProdPos hBound hCoreCuts.1 hCoreCuts.2
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hFCore, hCard, hEq⟩

/-- Successor forms at the seventh cutoff for sixteen exteriors. -/
theorem near_sixteen_seventh_successor_shape {m e b c v : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hv : v ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hvMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), v ≤ q)
    (hvHi : v < 1191 * 10 ^ 27) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 99 ∧ j ≤ 28 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 34 ∧ j ≤ 9 ∧ d ∈ U ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ j ≤ 1 ∧ d ∈ U ∧ f ∈ availableFactors b c ∧
      f ≤ 3429742051 ∧ v + 1 = 2 ^ a * 11 ^ j * d * f) := by
  refine successor_shape_with_bounds hP E hm4 he4 hb hc hD hU hUFloor hv hvMin hvHi
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  exact (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
    f ≤ (1191 * 10 ^ 27) / (2 * 41000000000000000000) → f ≤ 3429742051) b hb c hc

/-- Successor forms at the eighth cutoff for sixteen exteriors. -/
theorem near_sixteen_eighth_successor_shape {m e b c w : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hw : w ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hwMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), w ≤ q)
    (hwHi : w < 301 * 10 ^ 29) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 104 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 39 ∧ j ≤ 11 ∧ d ∈ U ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ U ∧ f ∈ availableFactors b c ∧
      f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f) := by
  refine successor_shape_with_bounds hP E hm4 he4 hb hc hD hU hUFloor hw hwMin hwHi
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  exact (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
    f ≤ (301 * 10 ^ 29) / (2 * 41000000000000000000) → f ≤ 165030587263) b hb c hc

/-- Successor forms at the ninth cutoff for sixteen exteriors. -/
theorem near_sixteen_ninth_successor_shape {m e b c z : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hz : z ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hzMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), z ≤ q)
    (hzHi : z < 7 * 10 ^ 37 + 15) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 125 ∧ j ≤ 36 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 4 ∧ z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 60 ∧ j ≤ 17 ∧ d ∈ U ∧ z + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ U ∧ f ∈ availableFactors b c ∧
      f ≤ b ∧ z + 1 = 2 ^ a * 11 ^ j * d * f) := by
  refine successor_shape_with_bounds hP E hm4 he4 hb hc hD hU hUFloor hz hzMin hzHi
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  exact (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
    f ≤ (7 * 10 ^ 37 + 15) / (2 * 41000000000000000000) → f ≤ b) b hb c hc

end OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
