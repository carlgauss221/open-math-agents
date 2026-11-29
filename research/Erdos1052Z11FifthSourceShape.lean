import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthSourceShape

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private pair_product_le from Erdos1052Z11SupportedSieveAfterCore38

/-- If a bounded successor contains an earlier far prime, its remaining factors
are powers of 2 and 11. -/
theorem bounded_source_shape {m e b x v K aMax jMax : ℕ} {P U : Finset ℕ}
    (hP : ∀ u ∈ P, u.Prime ∧ u ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ u ∈ P, (u + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ u ∈ P, u)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hUP : U ⊆ P) (hUFloor : ∀ u ∈ U, 58922351164924629223 ≤ u)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 11 → u ∣ x + 1 →
      u ∈ coreWith2179742219647188991 b ∪ U)
    (hxHi : x < K) (hvU : v ∈ U) (hvDiv : v ∣ x + 1)
    (hPairBound : K < 2 * 58922351164924629223 * 907039141)
    (hABound : K < 2 ^ (aMax + 1) * 58922351164924629223)
    (hJBound : K < 2 * 11 ^ (jMax + 1) * 58922351164924629223) :
    ∃ a j : ℕ, 1 ≤ a ∧ a ≤ aMax ∧ j ≤ jMax ∧ x + 1 = 2 ^ a * 11 ^ j * v := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hCore' : C ∪ U ⊆ P := Finset.union_subset hCore hUP
  have hFree' : free b ∪ U ⊆ C ∪ U := by
    intro c hc
    rcases Finset.mem_union.mp hc with hcF | hcU
    · exact Finset.mem_union_left _ (hFree hcF)
    · exact Finset.mem_union_right _ hcU
  have hNoEleven' : 11 ∉ free b ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hNoEleven h
    · have hFloor := hUFloor 11 h
      omega
  have hCover' : ∀ c ∈ C ∪ U,
      c = 5 ∨ c = 61 ∨ c ∈ free b ∪ U ∨ ∃ u ∈ C ∪ U, c ∣ u + 1 := by
    intro c hc
    rcases Finset.mem_union.mp hc with hcC | hcU
    · rcases hCover c hcC with hFive | hSixtyOne | hcFree | ⟨u, hu, hd⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hcFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨u, Finset.mem_union_left _ hu, hd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hcU)))
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore' hFree' hNoEleven' hCover' hxP hxOut hFactors
  have hPrime {c : ℕ} (hc : c ∈ T) : c.Prime := (hP c (hCore' (hFree' (hT hc)))).1
  have hvFloor := hUFloor v hvU
  have hvPrime := (hP v (hUP hvU)).1
  have hvT : v ∈ T := by
    rw [hEq] at hvDiv
    rcases hvPrime.dvd_mul.mp hvDiv with hPowers | hProd
    · rcases hvPrime.dvd_mul.mp hPowers with hTwo | hEleven
      · have hEq := Nat.prime_eq_prime_of_dvd_pow hvPrime Nat.prime_two hTwo
        omega
      · have hEq := Nat.prime_eq_prime_of_dvd_pow hvPrime (by decide : Nat.Prime 11) hEleven
        omega
    · obtain ⟨c, hc, hd⟩ := (Prime.dvd_finsetProd_iff hvPrime.prime fun c : ℕ => c).mp hProd
      have hEq := (Nat.prime_dvd_prime_iff_eq hvPrime (hPrime hc)).mp hd
      exact hEq.symm ▸ hc
  have hTwo : (2 : ℕ) ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hBound : 2 * (∏ c ∈ T, c) ≤ K := by
    calc
      _ ≤ (2 ^ a * 11 ^ j) * ∏ c ∈ T, c :=
        Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      _ ≤ _ := hEq ▸ Nat.succ_le_of_lt hxHi
  have hTonly : T = {v} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hvT, ?_⟩
    intro c hc
    by_contra hNe
    have hcFloor : 907039141 ≤ c := by
      rcases Finset.mem_union.mp (hT hc) with hcFree | hcU
      · exact free_lower b hb c hcFree
      · exact (by decide : 907039141 ≤ 58922351164924629223).trans (hUFloor c hcU)
    have hPos : 0 < ∏ u ∈ T, u := Finset.prod_pos fun u hu => (hPrime hu).pos
    have hPair := pair_product_le hPos hvT hc (Ne.symm hNe) hBound
    have hBad := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hvFloor) hcFloor).trans hPair
    exact (not_le_of_gt hPairBound) hBad
  rw [hTonly, Finset.prod_singleton] at hEq
  have hHi : 2 ^ a * 11 ^ j * v ≤ K := hEq ▸ Nat.succ_le_of_lt hxHi
  have haBound : a ≤ aMax := by
    by_contra! h
    have hPow : 2 ^ (aMax + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hBad := (Nat.mul_le_mul
      (hPow.trans (Nat.le_mul_of_pos_right (2 ^ a) (by positivity : 0 < 11 ^ j))) hvFloor).trans hHi
    exact (not_le_of_gt hABound) hBad
  have hjBound : j ≤ jMax := by
    by_contra! h
    have hPow : 11 ^ (jMax + 1) ≤ 11 ^ j := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hBad := (Nat.mul_le_mul (Nat.mul_le_mul hTwo hPow) hvFloor).trans hHi
    exact (not_le_of_gt hJBound) hBad
  exact ⟨a, j, ha, haBound, hjBound, hEq⟩

/-- An earlier far prime dividing the fifth successor has only the stated
powers of 2 and 11 in its cofactor. -/
theorem fifth_source_shape {m e b x v : ℕ} {P U : Finset ℕ}
    (hP : ∀ u ∈ P, u.Prime ∧ u ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ u ∈ P, (u + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ u ∈ P, u)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hUP : U ⊆ P) (hUFloor : ∀ u ∈ U, 58922351164924629223 ≤ u)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 11 → u ∣ x + 1 →
      u ∈ coreWith2179742219647188991 b ∪ U)
    (hxHi : x < 1200000000000000000000000) (hvU : v ∈ U) (hvDiv : v ∣ x + 1) :
    ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 14 ∧ j ≤ 3 ∧ x + 1 = 2 ^ a * 11 ^ j * v :=
  bounded_source_shape hP E hm4 he4 hb hCore hUP hUFloor hxP hxOut hFactors hxHi hvU hvDiv
    (by decide) (by decide) (by decide)

end OMA.Erdos1052Z11FifthSourceShape
