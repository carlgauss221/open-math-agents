import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes candidateCutoffs further_ge_after_candidate_of_balance)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

private theorem extend_free_data {C S : Finset ℕ} {d : ℕ}
    (hFree : S ⊆ C) (hNoEleven : 11 ∉ S)
    (hCover : ∀ c ∈ C, c = 5 ∨ c = 61 ∨ c ∈ S ∨ ∃ q ∈ C, c ∣ q + 1)
    (hFloor : ∀ c ∈ S, 907039141 ≤ c) (hdFloor : 907039141 ≤ d) :
    insert d S ⊆ insert d C ∧ 11 ∉ insert d S ∧
      (∀ c ∈ insert d C, c = 5 ∨ c = 61 ∨ c ∈ insert d S ∨ ∃ q ∈ insert d C, c ∣ q + 1) ∧
      ∀ c ∈ insert d S, 907039141 ≤ c := by
  refine ⟨Finset.insert_subset_insert d hFree, ?_, ?_, ?_⟩
  · intro h
    exact (Finset.mem_insert.mp h).elim (by omega) hNoEleven
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_self _ _)))
    · rcases hCover c hc with hFive | hSixtyOne | hUnused | ⟨q, hq, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hUnused)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_insert_of_mem hq, hDiv⟩))
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hdFloor
    · exact hFloor c hc

private theorem next_prime_floor {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b)) : 907039141 ≤ p := by
  have hCuts : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∃ t ∈ candidateCutoffs b, t.1 = c ∧ 907039141 ≤ t.2 := by decide +kernel
  obtain ⟨⟨d, L⟩, hCut, rfl, hFloor⟩ := hCuts b hb c hc
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hCore : coreWith2179742219647188991 b ⊆ P := fun q hq => hD (Finset.mem_insert_of_mem hq)
  have hcP := hD (Finset.mem_insert_self d (coreWith2179742219647188991 b))
  exact hFloor.trans (further_ge_after_candidate_of_balance hP E hb hCore hCut hcP hpP hpOut)

private theorem bounded_minimum_shape {m e x : ℕ} {P C S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : C ⊆ P)
    (hFree : S ⊆ C) (hNoEleven : 11 ∉ S)
    (hCover : ∀ c ∈ C, c = 5 ∨ c = 61 ∨ c ∈ S ∨ ∃ q ∈ C, c ∣ q + 1)
    (hFloor : ∀ c ∈ S, 907039141 ≤ c)
    (hx : x ∈ P \ C) (hMin : ∀ q ∈ P \ C, x ≤ q) (hxHi : x < 4500000000000000000000) :
    ∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 71 ∧ j ≤ 20 ∧ F ⊆ S ∧ F.card ≤ 2 ∧
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxTwo := (hP x hxP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hxP (show x + 1 < 2 * x by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hNoEleven hCover hxP hxOut hFactors
  let d := ∏ c ∈ F, c
  have hd : 0 < d := Finset.prod_pos fun c hc => (hP c (hCore (hFree (hF hc)))).1.pos
  have h11 : 0 < (11 : ℕ) ^ j := by positivity
  have hBound : 2 ^ a * 11 ^ j * d ≤ 4500000000000000000000 := hEq ▸ Nat.succ_le_of_lt hxHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have haMax : a ≤ 71 := by
    by_contra! hLarge
    have hPow : (2 : ℕ) ^ 72 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hLarge
    have hLargeLeft : (2 : ℕ) ^ a ≤ 2 ^ a * 11 ^ j * d :=
      (Nat.le_mul_of_pos_right _ h11).trans (Nat.le_mul_of_pos_right _ hd)
    exact (not_le_of_gt (by decide +kernel : 4500000000000000000000 < (2 : ℕ) ^ 72))
      (hPow.trans (hLargeLeft.trans hBound))
  have hjMax : j ≤ 20 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 21 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) hLarge
    have hLargeLeft : 2 * (11 : ℕ) ^ 21 ≤ 2 ^ a * 11 ^ j * d :=
      (Nat.mul_le_mul hTwo hPow).trans (Nat.le_mul_of_pos_right _ hd)
    exact (not_le_of_gt (by decide +kernel : 4500000000000000000000 < 2 * (11 : ℕ) ^ 21))
      (hLargeLeft.trans hBound)
  have hCard : F.card ≤ 2 := by
    by_contra! hLarge
    have hProdFloor : (907039141 : ℕ) ^ F.card ≤ d := by
      rw [← Finset.prod_const (s := F)]
      exact Finset.prod_le_prod' fun c hc => hFloor c (hF hc)
    have hPow : (907039141 : ℕ) ^ 3 ≤ 907039141 ^ F.card := Nat.pow_le_pow_right (by decide) hLarge
    have hTwoMul : 2 ≤ (2 : ℕ) ^ a * 11 ^ j := hTwo.trans (Nat.le_mul_of_pos_right _ h11)
    exact (not_le_of_gt (by decide +kernel : 4500000000000000000000 < 2 * (907039141 : ℕ) ^ 3))
      ((Nat.mul_le_mul hTwoMul (hPow.trans hProdFloor)).trans hBound)
  exact ⟨a, j, F, ha, haMax, hjMax, hF, hCard, hEq⟩

private theorem close_free_data {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    let D := insert c (coreWith2179742219647188991 b)
    let S := insert c (free b)
    S ⊆ D ∧ 11 ∉ S ∧ (∀ d ∈ D, d = 5 ∨ d = 61 ∨ d ∈ S ∨ ∃ q ∈ D, d ∣ q + 1) ∧
      ∀ d ∈ S, 907039141 ≤ d := by
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hcFloor := (by decide +kernel : ∀ d ∈ closePrimes, 907039141 ≤ d) c hc
  exact extend_free_data hFree hNoEleven hCover (free_lower b hb) hcFloor

/-- The first simple prime outside the close-prime core has a bounded successor shape. -/
theorem near_four_first_shape {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ v ∈ P, v.Prime ∧ v ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ v ∈ P, (v + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ v ∈ P, v)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hpMin : ∀ v ∈ P \ insert c (coreWith2179742219647188991 b), p ≤ v)
    (hpHi : p < 320000000000000000000) :
    ∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 71 ∧ j ≤ 20 ∧ F ⊆ insert c (free b) ∧ F.card ≤ 2 ∧
      p + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  obtain ⟨hFree, hNoEleven, hCover, hFloor⟩ := close_free_data hb hc
  exact bounded_minimum_shape hP E hm4 he4 hD hFree hNoEleven hCover hFloor hp hpMin (by omega)

/-- The next simple prime has a bounded successor shape after the first is added to the core. -/
theorem near_four_second_shape {m e b c p q : ℕ} {P : Finset ℕ}
    (hP : ∀ v ∈ P, v.Prime ∧ v ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ v ∈ P, (v + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ v ∈ P, v)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hqMin : ∀ v ∈ P \ insert p (insert c (coreWith2179742219647188991 b)), q ≤ v)
    (hqHi : q < 4500000000000000000000) :
    ∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 71 ∧ j ≤ 20 ∧ F ⊆ insert p (insert c (free b)) ∧
      F.card ≤ 2 ∧ q + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  obtain ⟨hFreeD, hNoElevenD, hCoverD, hFloorD⟩ := close_free_data hb hc
  have hpFloor := next_prime_floor hP E hb hc hD hp
  obtain ⟨hFreeNext, hNoElevenNext, hCoverNext, hFloorNext⟩ :=
    extend_free_data hFreeD hNoElevenD hCoverD hFloorD hpFloor
  exact bounded_minimum_shape hP E hm4 he4 (Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hD)
    hFreeNext hNoElevenNext hCoverNext hFloorNext hq hqMin hqHi

end OMA.Erdos1052Z11NearFourSuccessorShapes
