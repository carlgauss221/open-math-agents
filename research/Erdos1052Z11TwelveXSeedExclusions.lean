import Erdos1052Z11TwelveXSeedSieve
import Erdos1052Z11TwelveElevenBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveXSeedExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwelveXSeedData
  (twelveExteriorSeedCatalog twelve_exterior_seed_catalog_floor tenthCoreMultipliers tenth_core_multipliers_cover)
open OMA.Erdos1052Z11TwelveXSeedSieve
  (no_seed_divisor_of_core_shape no_seed_divisor_of_exterior_shape no_seed_divisor_of_mixed_shape)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

private theorem tenth_seed_shape {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hUP : U ⊆ P)
    (hUFloor : ∀ u ∈ U, 58922351164924629223 ≤ u)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ x + 1 →
      c ∈ coreWith2179742219647188991 b ∪ U)
    (hxHi : x < 52 * 10 ^ 28) (hDvd : x ∣ elevenSeed e) :
    ∃ j d : ℕ, x + 1 = 2 * 11 ^ j * d ∧
      ((j < 29 ∧ d ∈ tenthCoreMultipliers b) ∨ (j < 10 ∧ d ∈ U) ∨
        (j = 0 ∧ ∃ u ∈ U, ∃ c ∈ free b, d = u * c)) := by
  let C := coreWith2179742219647188991 b
  have heEven : e % 2 = 0 := by omega
  obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
  have hxFour : x % 4 = 1 := by
    by_contra hNoOne
    have hxOdd := hxPrime.eq_two_or_odd.resolve_left hxTwo
    have hxThree : x % 4 = 3 := by omega
    have hDouble : 2 * elevenSeed e = 11 ^ e + 1 := by
      simpa only [elevenSeed, add_comm] using (half_seed_spec heEven).1
    have hHalf : elevenSeed e ∣ 11 ^ e + 1 := by rw [← hDouble]; exact dvd_mul_left _ _
    exact no_even_seed_of_mod_four hxPrime hxThree heEven (hDvd.trans hHalf)
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hAllP : C ∪ U ⊆ P := Finset.union_subset hCore hUP
  have hAllFree : free b ∪ U ⊆ C ∪ U := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ (hFree hc)
    · exact Finset.mem_union_right _ hc
  have hAllNoEleven : 11 ∉ free b ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hNoEleven h
    · have := hUFloor 11 h
      omega
  have hAllCover : ∀ c ∈ C ∪ U,
      c = 5 ∨ c = 61 ∨ c ∈ free b ∪ U ∨ ∃ q ∈ C ∪ U, c ∣ q + 1 := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases hCover c hc with hFive | hSixtyOne | hcFree | ⟨q, hq, hd⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hcFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hc)))
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  have haOne : a = 1 := by
    by_contra hNe
    have haTwo : 2 ≤ a := by omega
    have hFourPow : 4 ∣ (2 : ℕ) ^ a := pow_dvd_pow 2 haTwo
    have hFour : 4 ∣ x + 1 := by
      rw [hEq]
      exact hFourPow.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have hMod := Nat.mod_eq_zero_of_dvd hFour
    omega
  rw [haOne, pow_one] at hEq
  let d := ∏ c ∈ T, c
  have hProductBound : 2 * 11 ^ j * d ≤ 52 * 10 ^ 28 := hEq ▸ Nat.succ_le_of_lt hxHi
  have hdBound : 2 * d ≤ 52 * 10 ^ 28 :=
    (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j))).trans hProductBound
  have hdPos : 0 < d := Finset.prod_pos fun c hc => (hP c (hAllP (hAllFree (hT hc)))).1.pos
  have hJBound {N lo : ℕ} (hLo : lo ≤ d) (hHi : 52 * 10 ^ 28 < 2 * 11 ^ N * lo) : j < N := by
    by_contra! hLarge
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hLarge
    exact (not_le_of_gt hHi)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPow) hLo).trans hProductBound)
  have hTFloor (c : ℕ) (hc : c ∈ T) : 907039141 ≤ c := by
    rcases Finset.mem_union.mp (hT hc) with hcF | hcU
    · exact free_lower b hb c hcF
    · exact (by decide : 907039141 ≤ 58922351164924629223).trans (hUFloor c hcU)
  have hProdFloor (S : Finset ℕ) (hST : S ⊆ T) : 907039141 ^ S.card ≤ ∏ c ∈ S, c := by
    rw [← Finset.prod_const (s := S)]
    exact Finset.prod_le_prod' fun c hc => hTFloor c (hST hc)
  refine ⟨j, d, hEq, ?_⟩
  by_cases hTU : ∃ u ∈ T, u ∈ U
  · obtain ⟨u, huT, huU⟩ := hTU
    let S := T.erase u
    have huFloor := hUFloor u huU
    have hdEq : d = u * ∏ c ∈ S, c := (Finset.mul_prod_erase T (fun c => c) huT).symm
    have hSBound : 2 * u * (∏ c ∈ S, c) ≤ 52 * 10 ^ 28 := by
      rw [mul_assoc, ← hdEq]
      exact hdBound
    have hSCard : S.card ≤ 1 := by
      by_contra! hBig
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 2 ≤ S.card by omega)
      have hBad := Nat.mul_le_mul (Nat.mul_le_mul_left 2 huFloor)
        (hPow.trans (hProdFloor S (Finset.erase_subset _ _)))
      exact (not_le_of_gt (by decide +kernel :
        52 * 10 ^ 28 < 2 * 58922351164924629223 * 907039141 ^ 2)) (hBad.trans hSBound)
    have hCases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hCases with hZero | hOne
    · have hdU : d = u := by simpa only [Finset.card_eq_zero.mp hZero, Finset.prod_empty, mul_one] using hdEq
      have hj := hJBound (N := 10) (hdU.symm ▸ huFloor) (by decide +kernel)
      exact Or.inr (Or.inl ⟨hj, hdU.symm ▸ huU⟩)
    · obtain ⟨c, hS⟩ := Finset.card_eq_one.mp hOne
      have hcS : c ∈ S := hS.symm ▸ Finset.mem_singleton_self c
      have hcT : c ∈ T := Finset.erase_subset _ _ hcS
      have hdPair : d = u * c := by simpa only [hS, Finset.prod_singleton] using hdEq
      have hcFree : c ∈ free b := by
        rcases Finset.mem_union.mp (hT hcT) with hcF | hcU
        · exact hcF
        · rw [hdPair, ← mul_assoc] at hdBound
          have hBad := Nat.mul_le_mul (Nat.mul_le_mul_left 2 huFloor) (hUFloor c hcU)
          exact ((not_le_of_gt (by decide +kernel :
            52 * 10 ^ 28 < 2 * 58922351164924629223 * 58922351164924629223)) (hBad.trans hdBound)).elim
      have hdLo : 58922351164924629223 * 907039141 ≤ d :=
        hdPair.symm ▸ Nat.mul_le_mul huFloor (free_lower b hb c hcFree)
      have hj := hJBound (N := 1) hdLo (by decide +kernel)
      exact Or.inr (Or.inr ⟨by omega, u, huU, c, hcFree, hdPair⟩)
  · have hTFree : T ⊆ free b := by
      intro c hc
      exact (Finset.mem_union.mp (hT hc)).resolve_right (fun hcU => hTU ⟨c, hc, hcU⟩)
    have hCard : T.card ≤ 3 := by
      by_contra! hBig
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 4 ≤ T.card by omega)
      have hBad := Nat.mul_le_mul_left 2 (hPow.trans (hProdFloor T (Finset.Subset.rfl)))
      exact (not_le_of_gt (by decide +kernel : 52 * 10 ^ 28 < 2 * 907039141 ^ 4)) (hBad.trans hdBound)
    exact Or.inl ⟨hJBound (N := 29) hdPos (by decide +kernel), tenth_core_multipliers_cover hb hTFree hCard hdBound⟩

/-- In the two exceptional exponent cases, the tenth exterior prime cannot divide the eleven seed. -/
theorem tenth_not_dvd_eleven_seed {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hUP : U ⊆ P)
    (hUCatalog : U ⊆ twelveExteriorSeedCatalog b)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ x + 1 →
      c ∈ coreWith2179742219647188991 b ∪ U)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 52 * 10 ^ 28)
    (heSmall : e = 82 ∨ e = 86) : ¬ x ∣ elevenSeed e := by
  intro hDvd
  have hUFloor (u : ℕ) (hu : u ∈ U) : 58922351164924629223 ≤ u :=
    twelve_exterior_seed_catalog_floor b hb u (hUCatalog hu)
  obtain ⟨j, d, hEq, hCases⟩ :=
    tenth_seed_shape hP E hm4 he4 hb hCore hUP hUFloor hxP hxOut hFactors hxHi hDvd
  rcases hCases with ⟨hj, hd⟩ | ⟨hj, hd⟩ | ⟨rfl, u, hu, c, hc, rfl⟩
  · exact no_seed_divisor_of_core_shape hb hd hj hxLo hxHi hEq heSmall hDvd
  · exact no_seed_divisor_of_exterior_shape hb (hUCatalog hd) hj hxLo hxHi hEq heSmall hDvd
  · exact no_seed_divisor_of_mixed_shape hb (hUCatalog hu) hc hxLo hxHi hEq heSmall hDvd

end OMA.Erdos1052Z11TwelveXSeedExclusions
