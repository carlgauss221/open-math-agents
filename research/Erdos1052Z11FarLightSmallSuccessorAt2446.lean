import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLightSmallSuccessorAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private def oddPartLimit : ℕ := 7450580596923828125000000000000000000

private theorem four_free_product_gt_limit {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hCard : F.card = 4) :
    oddPartLimit < ∏ d ∈ F, d := by
  have hChoose := Finset.mem_powersetCard.mpr ⟨hF, hCard⟩
  have hCases : ∀ c ∈ partners, c = 57541523965341613 ∨ c = 57541523968855453 := by
    decide +kernel
  rcases hCases b hb with rfl | rfl
  · exact (by decide +kernel :
      ∀ S ∈ (free 57541523965341613).powersetCard 4, oddPartLimit < ∏ d ∈ S, d) F hChoose
  · exact (by decide +kernel :
      ∀ S ∈ (free 57541523968855453).powersetCard 4, oddPartLimit < ∏ d ∈ S, d) F hChoose

/-- A small far exterior with binary successor valuation at least 26 has at
most three free core factors or one earlier exterior and one free core factor. -/
theorem core45_far_light_small_successor {n b p : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let a := padicValNat 2 (p + 1)
    U ⊆ T → (∀ d ∈ U, d ∈ farNinePrimeList) → p ∈ T → 26 ≤ a → 2 * p ≤ 10 ^ 45 + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ C ∪ U) →
      (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 3 ∧
        p + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ d ∈ farNinePrimeList, ∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 1 ∧
        p + 1 = 2 ^ a * 11 ^ j * d * ∏ q ∈ F, q) := by
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let a := padicValNat 2 (p + 1)
  change U ⊆ T → (∀ d ∈ U, d ∈ farNinePrimeList) → p ∈ T → 26 ≤ a → 2 * p ≤ 10 ^ 45 + 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ C ∪ U) → _
  intro hUT hCat hpT haLo hpHi hFactors
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hpT
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  let V := U.erase p
  have hVT : V ⊆ T := (Finset.erase_subset p U).trans hUT
  have hVP : V ⊆ P := fun q hq => (Finset.mem_sdiff.mp (hVT hq)).1
  have hVFloor (q : ℕ) (hq : q ∈ V) : 58922351164924629223 ≤ q :=
    far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent q (hVT hq)
  have hpAllOut : p ∉ C ∪ V := by
    intro hp
    rcases Finset.mem_union.mp hp with hpC | hpV
    · exact hpOut hpC
    · exact (Finset.mem_erase.mp hpV).1 rfl
  have hFactorsV (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hqDiv : q ∣ p + 1) : q ∈ C ∪ V := by
    rcases Finset.mem_union.mp (hFactors q hq hq2 hq11 hqDiv) with hqC | hqU
    · exact Finset.mem_union_left _ hqC
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hqU⟩)
      intro hEq
      subst q
      exact hq.prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hqDiv)
  have hAllP : C ∪ V ⊆ P := Finset.union_subset hCP hVP
  have hAllFree : free b ∪ V ⊆ C ∪ V :=
    Finset.union_subset_union hFree (Finset.Subset.refl V)
  have hAllNoEleven : 11 ∉ free b ∪ V := by
    intro hEleven
    rcases Finset.mem_union.mp hEleven with hElevenFree | hElevenV
    · exact hNoEleven hElevenFree
    · have hFloor := hVFloor 11 hElevenV
      omega
  have hAllCover : ∀ q ∈ C ∪ V,
      q = 5 ∨ q = 61 ∨ q ∈ free b ∪ V ∨ ∃ d ∈ C ∪ V, q ∣ d + 1 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqC | hqV
    · rcases hCover q hqC with hFive | hSixtyOne | hqFree | ⟨d, hd, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hqFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨d, Finset.mem_union_left _ hd, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hqV)))
  obtain ⟨k, j, _, F, hF, hShape⟩ := successor_shape_for_core hP E hm4 he4 hAllP hAllFree
    hAllNoEleven hAllCover hpP hpAllOut hFactorsV
  let B := ∏ d ∈ F, d
  have hPrime (d : ℕ) (hd : d ∈ F) : d.Prime ∧ d ≠ 2 := hP d (hAllP (hAllFree (hF hd)))
  have hBPos : 0 < B := Finset.prod_pos fun d hd => (hPrime d hd).1.pos
  have hOddB : ¬ (2 : ℕ) ∣ B := by
    apply Nat.prime_two.prime.not_dvd_finsetProd
    intro d hd hd2
    exact (hPrime d hd).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hPrime d hd).1).mp hd2).symm
  have hOddEleven : ¬ (2 : ℕ) ∣ 11 ^ j := fun hDiv =>
    (by decide : ¬ (2 : ℕ) ∣ 11) (Nat.prime_two.dvd_of_dvd_pow hDiv)
  have hOddPart : ¬ (2 : ℕ) ∣ 11 ^ j * B := fun hDiv =>
    (Nat.prime_two.dvd_mul.mp hDiv).elim hOddEleven hOddB
  have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hShapeAssoc : p + 1 = 2 ^ k * (11 ^ j * B) := by
    simpa only [Nat.mul_assoc, B] using hShape
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have haEq : a = k := by
    change padicValNat 2 (p + 1) = k
    have hTwoPos : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
    rw [hShapeAssoc, padicValNat.mul hTwoPos.ne' (Nat.mul_pos hElevenPos hBPos).ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hOddPart, add_zero]
  have hShapeA : p + 1 = 2 ^ a * 11 ^ j * B := by rw [haEq]; exact hShape
  have hProdScaled : (2 : ℕ) ^ 26 * B ≤ p + 1 := calc
    _ ≤ (2 : ℕ) ^ a * (11 ^ j * B) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) haLo) (Nat.le_mul_of_pos_left _ hElevenPos)
    _ = p + 1 := by rw [haEq, hShapeAssoc]
  have hProdCap : B ≤ oddPartLimit := by
    change 67108864 * B ≤ p + 1 at hProdScaled
    change B ≤ 7450580596923828125000000000000000000
    omega
  let D := F ∩ V
  let R := F \ V
  have hRFree : R ⊆ free b := fun d hd =>
    (Finset.mem_union.mp (hF (Finset.mem_sdiff.mp hd).1)).resolve_right (Finset.mem_sdiff.mp hd).2
  have hDProd : (58922351164924629223 : ℕ) ^ D.card ≤ ∏ d ∈ D, d := by
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' fun d hd => hVFloor d (Finset.mem_inter.mp hd).2
  have hRPos : 0 < ∏ d ∈ R, d := Finset.prod_pos fun d hd =>
    (hPrime d (Finset.mem_sdiff.mp hd).1).1.pos
  have hSplit : (∏ d ∈ D, d) * (∏ d ∈ R, d) = B :=
    Finset.prod_inter_mul_prod_sdiff F V (fun d => d)
  have hDCard : D.card ≤ 1 := by
    by_contra! hLarge
    have hLower : (58922351164924629223 : ℕ) ^ 2 ≤ B := calc
      _ ≤ ∏ d ∈ D, d := (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hLarge)).trans hDProd
      _ ≤ (∏ d ∈ D, d) * (∏ d ∈ R, d) := Nat.le_mul_of_pos_right _ hRPos
      _ = B := hSplit
    exact (not_le_of_gt (by decide +kernel : oddPartLimit < 58922351164924629223 ^ 2))
      (hLower.trans hProdCap)
  by_cases hZero : D.card = 0
  · have hEmpty := Finset.card_eq_zero.mp hZero
    have hProdEq : (∏ d ∈ R, d) = B := by simpa only [hEmpty, Finset.prod_empty, one_mul] using hSplit
    have hRCard : R.card ≤ 3 := by
      by_contra! hLarge
      obtain ⟨S, hSR, hSCard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hLarge)
      have hMax := four_free_product_gt_limit hb (hSR.trans hRFree) hSCard
      have hLe : (∏ d ∈ S, d) ≤ B := calc
        _ ≤ ∏ d ∈ R, d := Finset.prod_le_prod_of_subset_of_one_le' hSR fun d hd _ =>
          (by decide : (1 : ℕ) ≤ 907039141).trans (free_lower b hb d (hRFree hd))
        _ = B := hProdEq
      exact hMax.not_ge (hLe.trans hProdCap)
    exact Or.inl ⟨j, R, hRFree, hRCard, by simpa only [hProdEq] using hShapeA⟩
  · have hOne : D.card = 1 := by omega
    obtain ⟨d, hD⟩ := Finset.card_eq_one.mp hOne
    have hdD : d ∈ D := hD.symm ▸ Finset.mem_singleton_self d
    have hdV := (Finset.mem_inter.mp hdD).2
    have hdU := (Finset.mem_erase.mp hdV).2
    have hProdEq : d * (∏ q ∈ R, q) = B := by simpa only [hD, Finset.prod_singleton] using hSplit
    have hRCard : R.card ≤ 1 := by
      by_contra! hLarge
      have hRProd : (907039141 : ℕ) ^ R.card ≤ ∏ q ∈ R, q := by
        rw [← Finset.prod_const (s := R)]
        exact Finset.prod_le_prod' fun q hq => free_lower b hb q (hRFree hq)
      have hLower : (58922351164924629223 : ℕ) * 907039141 ^ 2 ≤ B := calc
        _ ≤ d * (∏ q ∈ R, q) := Nat.mul_le_mul (hVFloor d hdV)
          ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hLarge)).trans hRProd)
        _ = B := hProdEq
      exact (not_le_of_gt (by decide +kernel : oddPartLimit < 58922351164924629223 * 907039141 ^ 2))
        (hLower.trans hProdCap)
    refine Or.inr ⟨d, hCat d hdU, j, R, hRFree, hRCard, ?_⟩
    rw [Nat.mul_assoc (2 ^ a * 11 ^ j) d, hProdEq]
    exact hShapeA

#print axioms core45_far_light_small_successor

end OMA.Erdos1052Z11FarLightSmallSuccessorAt2446
