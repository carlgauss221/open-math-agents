import Erdos1052Z11FarShortElevenSeedShapeData
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Erdos1052Z11FarSmallBinaryCoreMultipliers
import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarEighteenNinePrefix
import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11FarNinePrimeSeedExclusions
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11FarEighteenNinePrefix (core45_far_nine_in_catalog_at_eighteen)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private freeList free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

/-- The other small exterior that enters the successor is prime and one modulo three. -/
def FarShortPrimeLaterMultiplier (b j M : ℕ) : Prop :=
  ∃ z f : ℕ, 58922351164924629223 ≤ z ∧ z ≤ 5 * 10 ^ 33 ∧
    FarShortEarlierShape b z ∧ f ∈ farShortSingleFreeMultipliers b ∧ M = z * f ∧
    j ≤ 13 ∧ z.Prime ∧ z % 3 = 1

def FarShortPrimeSmallSeedShape (b q : ℕ) : Prop :=
  ∃ j M : ℕ, j ≤ 32 ∧ q + 1 = 2 * 11 ^ j * M ∧
    (FarShortBaseMultiplier b M ∨ FarShortPrimeLaterMultiplier b j M)

private theorem single_free_product_mem {b : ℕ} {F : Finset ℕ}
    (hF : F ⊆ free b) (hCard : F.card ≤ 1) :
    (∏ f ∈ F, f) ∈ farShortSingleFreeMultipliers b := by
  have hCases : F.card = 0 ∨ F.card = 1 := by omega
  rcases hCases with hZero | hOne
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact List.mem_cons_self
  · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hOne
    have hf : f ∈ (freeList b).toFinset := hF (Finset.mem_singleton_self f)
    rw [Finset.prod_singleton]
    exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hf)

private theorem single_free_positive {b f : ℕ} (hb : b ∈ partners)
    (hf : f ∈ farShortSingleFreeMultipliers b) : 0 < f := by
  rcases List.mem_cons.mp hf with rfl | hFree
  · decide
  · exact (by decide : 0 < 907039141).trans_le
      (free_lower b hb f (List.mem_toFinset.mpr hFree))

/-- Below the small exterior cutoff, at most one earlier exterior occurs in a successor. -/
private theorem small_successor_form {m e b x : ℕ} {P V : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCP : coreWith2179742219647188991 b ⊆ P)
    (hV : V ⊆ P \ coreWith2179742219647188991 b)
    (hVFloor : ∀ d ∈ V, 58922351164924629223 ≤ d)
    (hx : x ∈ P \ (coreWith2179742219647188991 b ∪ V))
    (hxMin : ∀ p ∈ P \ (coreWith2179742219647188991 b ∪ V), x ≤ p)
    (hxHi : x ≤ 10 ^ 34) :
    ∃ a j M : ℕ, 1 ≤ a ∧ a ≤ 112 ∧ j ≤ 32 ∧ x + 1 = 2 ^ a * 11 ^ j * M ∧
      (M ∈ farSmallBinaryCoreMultiplierList b ∨
        ∃ d ∈ V, ∃ f ∈ farShortSingleFreeMultipliers b, M = d * f) := by
  let C := coreWith2179742219647188991 b
  let exteriorFloor : ℕ := 58922351164924629223
  let coreFloor : ℕ := 907039141
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hVP : V ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hV hd)).1
  have hAllP : C ∪ V ⊆ P := Finset.union_subset hCP hVP
  have hAllFree : free b ∪ V ⊆ C ∪ V :=
    Finset.union_subset_union hFree (Finset.Subset.refl V)
  have hAllNoEleven : 11 ∉ free b ∪ V := by
    intro h
    rcases Finset.mem_union.mp h with hFreeMem | hVMem
    · exact hNoEleven hFreeMem
    · exact (by decide : ¬ exteriorFloor ≤ 11) (hVFloor 11 hVMem)
  have hAllCover : ∀ d ∈ C ∪ V,
      d = 5 ∨ d = 61 ∨ d ∈ free b ∪ V ∨ ∃ p ∈ C ∪ V, d ∣ p + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdC | hdV
    · rcases hCover d hdC with hFive | hSixtyOne | hdFree | ⟨p, hp, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨p, Finset.mem_union_left _ hp, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdV)))
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxTwo := (hP x hxP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun p hpP hpOut => hxMin p (Finset.mem_sdiff.mpr ⟨hpP, hpOut⟩)) hxP
    (show x + 1 < 2 * x by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  let D := F ∩ V
  let R := F \ V
  have hRFree : R ⊆ free b := fun d hd =>
    (Finset.mem_union.mp (hF (Finset.mem_sdiff.mp hd).1)).resolve_right (Finset.mem_sdiff.mp hd).2
  have hDProd : exteriorFloor ^ D.card ≤ ∏ d ∈ D, d := by
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' fun d hd => hVFloor d (Finset.mem_inter.mp hd).2
  have hRProd : coreFloor ^ R.card ≤ ∏ f ∈ R, f := by
    rw [← Finset.prod_const (s := R)]
    exact Finset.prod_le_prod' fun f hf => free_lower b hb f (hRFree hf)
  have hSplit : (∏ d ∈ D, d) * (∏ f ∈ R, f) = ∏ d ∈ F, d :=
    Finset.prod_inter_mul_prod_sdiff F V (fun d => d)
  have hShape : x + 1 = 2 ^ a * 11 ^ j * (∏ d ∈ D, d) * (∏ f ∈ R, f) := by
    rw [Nat.mul_assoc, hSplit]
    exact hEq
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ D, d) * (∏ f ∈ R, f) ≤ 10 ^ 34 + 1 :=
    hShape ▸ Nat.add_le_add_right hxHi 1
  have hLower {a' j' i k : ℕ} (ha' : a' ≤ a) (hj' : j' ≤ j) (hi : i ≤ D.card)
      (hk : k ≤ R.card) : 2 ^ a' * 11 ^ j' * exteriorFloor ^ i * coreFloor ^ k ≤ 10 ^ 34 + 1 := by
    have hBinary := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha'
    have hEleven := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hj'
    have hDLower := (Nat.pow_le_pow_right (by decide : 0 < exteriorFloor) hi).trans hDProd
    have hRLower := (Nat.pow_le_pow_right (by decide : 0 < coreFloor) hk).trans hRProd
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hBinary hEleven) hDLower) hRLower).trans hBound
  have haHi : a ≤ 112 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide : (10 : ℕ) ^ 34 + 1 < 2 ^ 113 * 11 ^ 0 * exteriorFloor ^ 0 * coreFloor ^ 0))
      (hLower hLarge (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  have hjHi : j ≤ 32 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide : (10 : ℕ) ^ 34 + 1 < 2 ^ 1 * 11 ^ 33 * exteriorFloor ^ 0 * coreFloor ^ 0))
      (hLower ha hLarge (Nat.zero_le _) (Nat.zero_le _))
  have hDCard : D.card ≤ 1 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide : (10 : ℕ) ^ 34 + 1 < 2 ^ 1 * 11 ^ 0 * exteriorFloor ^ 2 * coreFloor ^ 0))
      (hLower ha (Nat.zero_le _) hLarge (Nat.zero_le _))
  have hCases : D.card = 0 ∨ D.card = 1 := by omega
  rcases hCases with hZero | hOne
  · have hRCard : R.card ≤ 3 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide : (10 : ℕ) ^ 34 + 1 < 2 ^ 1 * 11 ^ 0 * exteriorFloor ^ 0 * coreFloor ^ 4))
        (hLower ha (Nat.zero_le _) (Nat.zero_le _) hLarge)
    rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty, mul_one] at hShape
    have hTwo : 2 ≤ (2 : ℕ) ^ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hMCap : 2 * (∏ f ∈ R, f) ≤ 10 ^ 45 := by
      have hProd := Nat.mul_le_mul_right (∏ f ∈ R, f) (Nat.mul_le_mul hTwo hEleven)
      rw [mul_one, ← hShape] at hProd
      exact hProd.trans ((Nat.add_le_add_right hxHi 1).trans (by decide))
    exact ⟨a, j, ∏ f ∈ R, f, ha, haHi, hjHi, hShape,
      Or.inl (far_small_binary_core_multiplier_mem hb hRFree (hRCard.trans (by decide)) hMCap)⟩
  · have hRCard : R.card ≤ 1 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide : (10 : ℕ) ^ 34 + 1 < 2 ^ 1 * 11 ^ 0 * exteriorFloor ^ 1 * coreFloor ^ 2))
        (hLower ha (Nat.zero_le _) hOne.ge hLarge)
    obtain ⟨d, hSingle⟩ := Finset.card_eq_one.mp hOne
    have hdD : d ∈ D := hSingle.symm ▸ Finset.mem_singleton_self d
    have hdV := (Finset.mem_inter.mp hdD).2
    rw [hSingle, Finset.prod_singleton] at hShape
    exact ⟨a, j, d * (∏ f ∈ R, f), ha, haHi, hjHi, by simpa only [Nat.mul_assoc] using hShape,
      Or.inr ⟨d, hdV, ∏ f ∈ R, f, single_free_product_mem hRFree hRCard, rfl⟩⟩

/-- A small eleven seed divisor has a successor in one of the three bounded families. -/
theorem core45_far_small_eleven_seed_shape_with_prime_predecessor {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (htPrime : (n.factorization 11 / 2).Prime) (htLo : 191 ≤ n.factorization 11 / 2)
    (htHi : n.factorization 11 / 2 < 59244) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let t := n.factorization 11 / 2
    T.card ≤ 18 → q ∈ S → q ∣ (1 + 11 ^ n.factorization 11) / 122 →
      58922351164924629223 ≤ q ∧ q ≤ 10 ^ 34 ∧ 4 * t ∣ q - 1 ∧ FarShortPrimeSmallSeedShape b q := by
  intro P T S t hCount hq hqY
  let C := coreWith2179742219647188991 b
  let e := n.factorization 11
  change t.Prime at htPrime
  change 191 ≤ t at htLo
  change t < 59244 at htHi
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  obtain ⟨_, _, hSCard, hSmall, _⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change S.card = 11 at hSCard
  change ∀ p ∈ S, p ≤ 10 ^ 34 at hSmall
  obtain ⟨U, hU, hUCard, hUList⟩ :=
    core45_far_nine_in_catalog_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have hUS : U ⊆ S := by
    intro p hp
    obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp (hU hp)
    exact Finset.mem_filter.mpr ⟨hpT, hpHi.trans (by decide)⟩
  have hDifference : (S \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
  have hqPrime : q.Prime := (hP q (Finset.mem_sdiff.mp hqT).1).1
  have hqFloor := hFloor q hqT
  have heEq : e = 2 * t := by dsimp only [e, t]; omega
  have htOdd : Odd t := htPrime.eq_two_or_odd'.resolve_left (by omega)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw : q ∣ 1 + 11 ^ (2 * t) := by
    rw [← heEq]
    exact hqY.trans (Nat.div_dvd_of_dvd h122)
  have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hqPrime
    ((by decide : 61 < 58922351164924629223).trans_le hqFloor) htPrime htOdd hRaw
  have hqOut : q ∉ U := by
    intro hqU
    exact far_nine_prime_eleven_not_dvd q (hUList q hqU) t htPrime htLo htHi hOrder
      (by simpa only [Nat.add_comm] using hRaw)
  have hShapeAll (p : ℕ) (hp : p ∈ S) :
      ∃ a j M : ℕ, 1 ≤ a ∧ a ≤ 112 ∧ j ≤ 32 ∧ p + 1 = 2 ^ a * 11 ^ j * M ∧
        (M ∈ farSmallBinaryCoreMultiplierList b ∨
          ∃ d ∈ S, d < p ∧ ∃ f ∈ farShortSingleFreeMultipliers b, M = d * f) := by
    let V := S.filter (fun d => d < p)
    have hVT : V ⊆ T := fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
    have hpRest : p ∈ P \ (C ∪ V) := by
      refine Finset.mem_sdiff.mpr ⟨hpP, ?_⟩
      intro hMem
      rcases Finset.mem_union.mp hMem with hPC | hPV
      · exact hpOut hPC
      · exact (Nat.lt_irrefl p) (Finset.mem_filter.mp hPV).2
    have hpMin (r : ℕ) (hr : r ∈ P \ (C ∪ V)) : p ≤ r := by
      obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
      apply le_of_not_gt
      intro hrLt
      have hrT : r ∈ T := Finset.mem_sdiff.mpr
        ⟨hrP, fun hrC => hrOut (Finset.mem_union_left V hrC)⟩
      have hrS : r ∈ S := Finset.mem_filter.mpr
        ⟨hrT, hrLt.le.trans (Finset.mem_filter.mp hp).2⟩
      exact hrOut (Finset.mem_union_right C (Finset.mem_filter.mpr ⟨hrS, hrLt⟩))
    obtain ⟨a, j, M, ha, haHi, hj, hEq, hM⟩ :=
      small_successor_form hP E hm4 he4 hb hCP hVT (fun d hd => hFloor d (hVT hd))
        hpRest hpMin (hSmall p hp)
    refine ⟨a, j, M, ha, haHi, hj, hEq, hM.imp id ?_⟩
    rintro ⟨d, hd, f, hf, hEq'⟩
    obtain ⟨hdS, hdp⟩ := Finset.mem_filter.mp hd
    exact ⟨d, hdS, hdp, f, hf, hEq'⟩
  obtain ⟨a, j, M, ha, _, hj, hEq, hM⟩ := hShapeAll q hq
  have hFour : 4 ∣ q - 1 := (dvd_mul_right 4 t).trans hOrder
  have haOne := successor_exponent_one (r := 11 ^ j * M) hqPrime.two_le ha hFour
    (by simpa only [Nat.mul_assoc] using hEq)
  have hqEq : q + 1 = 2 * 11 ^ j * M := by simpa only [haOne, pow_one] using hEq
  refine ⟨hqFloor, hSmall q hq, hOrder, j, M, hj, hqEq, ?_⟩
  rcases hM with hCoreM | ⟨z, hzS, hzq, f, hf, hMF⟩
  · exact Or.inl (Or.inl hCoreM)
  by_cases hzU : z ∈ U
  · exact Or.inl (Or.inr ⟨z, hUList z hzU, f, hf, hMF⟩)
  · have hPair : S \ U = {z, q} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_sdiff.mpr ⟨hzS, hzU⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_sdiff.mpr ⟨hq, hqOut⟩
      · rw [hDifference, Finset.card_pair (ne_of_lt hzq)]
    have hzShape : FarShortEarlierShape b z := by
      obtain ⟨a', j', M', ha', haHi', hj', hEq', hM'⟩ := hShapeAll z hzS
      refine ⟨a', j', M', ha', haHi', hj', hEq', hM'.imp id ?_⟩
      rintro ⟨d, hdS, hdz, f', hf', hF'⟩
      have hdU : d ∈ U := by
        by_contra hdOut
        have hdBoth : d ∈ S \ U := Finset.mem_sdiff.mpr ⟨hdS, hdOut⟩
        rw [hPair] at hdBoth
        rcases Finset.mem_insert.mp hdBoth with hdz' | hdq'
        · omega
        · have hEqD := Finset.mem_singleton.mp hdq'
          omega
      exact ⟨d, hUList d hdU, f', hf', hF'⟩
    have hzFloor := hFloor z (Finset.mem_filter.mp hzS).1
    have hzLe : z ≤ M := by
      rw [hMF]
      have hfOne : 1 ≤ f := single_free_positive hb hf
      simpa only [mul_one] using Nat.mul_le_mul_left z hfOne
    have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hzDouble : 2 * z ≤ q + 1 := by
      rw [hqEq]
      exact Nat.mul_le_mul (by simpa only [mul_one] using Nat.mul_le_mul_left 2 hEleven) hzLe
    have hzHi : z ≤ 5 * 10 ^ 33 := by
      have hqHi := hSmall q hq
      norm_num at hqHi ⊢
      omega
    have hjHi : j ≤ 13 := by
      by_contra! hBig
      have hTest : (10 : ℕ) ^ 34 + 1 < 2 * 11 ^ 14 * 58922351164924629223 := by decide
      have hScale := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hBig)
      apply hTest.not_ge
      calc
        _ ≤ (2 * 11 ^ j) * M := Nat.mul_le_mul hScale (hzFloor.trans hzLe)
        _ = q + 1 := hqEq.symm
        _ ≤ _ := Nat.add_le_add_right (hSmall q hq) 1
    have hzT : z ∈ T := (Finset.mem_filter.mp hzS).1
    have hzPrime : z.Prime := (hP z (Finset.mem_sdiff.mp hzT).1).1
    have hzMod : z % 3 = 1 := core45_exterior_mod_three h hS hm4 hb hCore z hzT
    exact Or.inr ⟨z, f, hzFloor, hzHi, hzShape, hf, hMF, hjHi, hzPrime, hzMod⟩

#print axioms core45_far_small_eleven_seed_shape_with_prime_predecessor

end OMA.Erdos1052Z11FarShortElevenSeedShapes
