import Erdos1052Z11FarNineCompositeLastSmallUsesExterior
import Erdos1052Z11FarOrderedTenMatchesLastSmall
import Erdos1052Z11FarTwoParentShortBlock
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineCompositeLastSmallOneExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarTwentyTenthMinimum (core45_far_twenty_tenth_minimum_in_catalog)
open OMA.Erdos1052Z11FarOrderedTenMatchesLastSmall (ordered_ten_matches_last_small)
open OMA.Erdos1052Z11FarNineCompositeLastSmallUsesExterior (core45_far_nine_composite_last_small_uses_exterior)
open OMA.Erdos1052Z11FarTwoParentShortBlock (far_nine_mem_tenth_shape far_two_parent_short_block_not_dvd)
open private free from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

private theorem pair_in_increasing_order {D : Finset ℕ} (hCard : D.card = 2) :
    ∃ a b : ℕ, a < b ∧ D = {a,b} := by
  obtain ⟨a,b,hNe,hPair⟩ := Finset.card_eq_two.mp hCard
  rcases lt_or_gt_of_ne hNe with h | h
  · exact ⟨a,b,h,hPair⟩
  · refine ⟨b,a,h,hPair.trans ?_⟩
    ext d
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]

/-- The largest small exterior dividing a short eleven block uses exactly
one earlier exterior in its successor in the far nine-large profile. -/
theorem core45_far_nine_composite_last_small_one_exterior {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    T.card ≤ 20 → G.card = 9 → ¬ t.Prime →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ q ∈ U, q ∈ farNinePrimeList) ∧
        ∃ x ∈ S \ U, x ∈ farTenthShapeList ∧ (∀ q ∈ U, q < x) ∧
          ∃ p ∈ S, p.Prime ∧ S \ insert x U = {p} ∧ (∀ q ∈ insert x U, q < p) ∧
            ∃ i ∈ compositeElevenShortBlockIndices, i ∣ t ∧ p ∣ seedAt i ∧
              ∃ a ∈ insert x U, a ∈ farTenthShapeList ∧
                ∃ (j : ℕ) (R : Finset ℕ), j % 2 = 0 ∧ R ⊆ free b ∧ R.card ≤ 2 ∧
                  j ≤ 22 ∧ (0 < R.card → j ≤ 14) ∧ (R.card = 2 → j ≤ 6) ∧
                  (∀ d ∈ insert a R, ∀ r ∈ C ∪ insert x U, ¬ d ∣ r + 1) ∧
                  p + 1 = 2 * 11 ^ j * a * (∏ d ∈ R, d) := by
  intro P C T S G t hCount hNine hComp
  obtain ⟨V₀,hV₀S,hV₀Card,_,x₀,hx₀S,_,_,p,hpS,hpPrime,hOnly,hLast,
    i,hi,hiDvd,hpI,j,D,R,_,hjEven,hDV,hRFree,hDLo,hDHi,hOne,hTwo,hUnused,hEq⟩ :=
    core45_far_nine_composite_last_small_uses_exterior h hS hm4 he4 hb hCore hAbsent
      hCount hNine hComp
  let V := insert x₀ V₀
  change S \ V = {p} at hOnly
  change ∀ q ∈ V, q < p at hLast
  have hVS : V ⊆ S := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx₀S).1,hV₀S⟩
  have hVCard : V.card = 10 := by
    dsimp only [V]
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx₀S).2,hV₀Card]
  obtain ⟨U,hUS,hUCard,hUCatalog,hOrder,x,hxS,hxMin,hxCatalog⟩ :=
    core45_far_twenty_tenth_minimum_in_catalog h hS hm4 he4 hb hCore hAbsent hCount hNine
  have hxMinSmall (q : ℕ) (hq : q ∈ S \ U) : x ≤ q := by
    obtain ⟨hqS,hqU⟩ := Finset.mem_sdiff.mp hq
    exact hxMin q (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_filter _ hqS,hqU⟩)
  have hMatch : insert x U = V := ordered_ten_matches_last_small
    hUS hUCard hxS hOrder hxMinSmall hVS hVCard hOnly hLast
  have hDSub : D ⊆ insert x U := by rw [hMatch]; exact hDV
  have hNewLast (q : ℕ) (hq : q ∈ insert x U) : q < p := hLast q (hMatch ▸ hq)
  have hCat (q : ℕ) (hq : q ∈ insert x U) : q ∈ farTenthShapeList := by
    rcases Finset.mem_insert.mp hq with hEqX | hqU
    · exact hEqX.symm ▸ hxCatalog
    · exact far_nine_mem_tenth_shape (hUCatalog q hqU)
  have hpHi : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hpS).2
  have hDOne : D.card = 1 := by
    by_contra hNot
    have hDTwo : D.card = 2 := by omega
    obtain ⟨hREmpty,hjSmall⟩ := hTwo hDTwo
    obtain ⟨a,c,hAC,hPair⟩ := pair_in_increasing_order hDTwo
    have haD : a ∈ D := hPair.symm ▸ Finset.mem_insert_self a {c}
    have hcD : c ∈ D := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
    have haPrefix := hDSub haD
    have hcPrefix := hDSub hcD
    have haU : a ∈ U := by
      rcases Finset.mem_insert.mp haPrefix with haX | haU
      · have hcU : c ∈ U := (Finset.mem_insert.mp hcPrefix).resolve_left
          (fun hcX => hAC.ne (haX.trans hcX.symm))
        have hcLt := hOrder c hcU x hxS
        omega
      · exact haU
    have haFirst := hUCatalog a haU
    have hpLo := (far_nine_prime_list_floor haFirst).trans (hNewLast a haPrefix).le
    have haNot : a ∉ ({c} : Finset ℕ) := fun haC => hAC.ne (Finset.mem_singleton.mp haC)
    have hpShape : p + 1 = 2 * 11 ^ j * a * c := by
      rw [hEq,hPair,hREmpty,Finset.prod_empty,mul_one,Finset.prod_insert haNot,Finset.prod_singleton]
      exact (Nat.mul_assoc _ _ _).symm
    exact far_two_parent_short_block_not_dvd hpPrime hpLo hpHi haFirst (hCat c hcPrefix)
      hAC hjSmall hjEven hpShape hi hpI
  obtain ⟨a,hA⟩ := Finset.card_eq_one.mp hDOne
  have haD : a ∈ D := hA.symm ▸ Finset.mem_singleton_self a
  have haPrefix := hDSub haD
  obtain ⟨hRCount,hjHi,hjMid,hjLo⟩ := hOne hDOne
  have hShape : p + 1 = 2 * 11 ^ j * a * (∏ d ∈ R, d) := by
    rw [hEq,hA,Finset.prod_singleton]
  have hUnused' (d : ℕ) (hd : d ∈ insert a R) : ∀ r ∈ C ∪ insert x U, ¬ d ∣ r + 1 := by
    rw [hMatch]
    apply hUnused d
    rw [hA,Finset.singleton_union]
    exact hd
  exact ⟨U,hUS,hUCard,hUCatalog,x,hxS,hxCatalog,fun q hq => hOrder q hq x hxS,
    p,hpS,hpPrime,hMatch.symm ▸ hOnly,hNewLast,i,hi,hiDvd,hpI,a,haPrefix,hCat a haPrefix,
    j,R,hjEven,hRFree,hRCount,hjHi,hjMid,hjLo,hUnused',hShape⟩

#print axioms core45_far_nine_composite_last_small_one_exterior

end OMA.Erdos1052Z11FarNineCompositeLastSmallOneExterior
