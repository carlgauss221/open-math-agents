import Erdos1052Z11SeparateListFactorsOutsidePrefix

namespace OMA.Erdos1052Z11SeedBlockBudget

open scoped BigOperators
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)

set_option maxHeartbeats 1200000

private theorem seed_block_factors {T U : Finset ℕ} {r : ℕ} {A B : List ℕ}
    (hU : U ⊆ T) (hT : ∀ p ∈ T, p.Prime) (hr : r ∈ T \ U)
    (hrA : ¬ r ∣ A.prod) (hrB : ¬ r ∣ B.prod)
    (hDvd : A.prod * B.prod ∣ ∏ p ∈ T, p)
    (hA : ∀ a ∈ A, (∏ p ∈ U, p) < a) (hB : ∀ b ∈ B, (∏ p ∈ U, p) < b) :
    ∃ V ⊆ T.erase r \ U, V.card = A.length + B.length ∧
      ∀ p ∈ V, p ∣ A.prod * B.prod := by
  obtain ⟨hrT, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hErase : U ⊆ T.erase r := Finset.subset_erase.mpr ⟨hU, hrOut⟩
  have hCoprime : (A.prod * B.prod).Coprime r :=
    ((hT r hrT).coprime_iff_not_dvd.mpr (fun h =>
      ((hT r hrT).dvd_mul.mp h).elim hrA hrB)).symm
  have hAfterErase : (A ++ B).prod ∣ ∏ p ∈ T.erase r, p := by
    rw [List.prod_append]
    apply hCoprime.dvd_of_dvd_mul_left
    rw [Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact hDvd
  have hLarge (p : ℕ) (hp : p ∈ A ++ B) : (∏ p ∈ U, p) < p :=
    (List.mem_append.mp hp).elim (hA p) (hB p)
  obtain ⟨V, hV, hCard, hFactors⟩ := separate_list_factors_outside_prefix hErase
    (fun p hp => hT p (Finset.mem_of_mem_erase hp)) hAfterErase hLarge
  refine ⟨V, hV, by simpa only [List.length_append] using hCard, ?_⟩
  intro p hp
  simpa only [List.prod_append] using hFactors p hp

private theorem card_seed_complement {T U : Finset ℕ} {r : ℕ}
    (hU : U ⊆ T) (hr : r ∈ T \ U) : (T.erase r \ U).card + U.card + 1 = T.card := by
  obtain ⟨hrT, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hErase : U ⊆ T.erase r := Finset.subset_erase.mpr ⟨hU, hrOut⟩
  rw [Finset.card_sdiff_add_card_eq_card hErase, Finset.card_erase_add_one hrT]

/-- Disjoint seed blocks larger than the prefix product consume distinct
places outside the prefix and the designated nonseed prime. -/
theorem seed_block_budget {T U : Finset ℕ} {r : ℕ} {A B : List ℕ}
    (hU : U ⊆ T) (hT : ∀ p ∈ T, p.Prime) (hr : r ∈ T \ U)
    (hrA : ¬ r ∣ A.prod) (hrB : ¬ r ∣ B.prod)
    (hDvd : A.prod * B.prod ∣ ∏ p ∈ T, p)
    (hA : ∀ a ∈ A, (∏ p ∈ U, p) < a) (hB : ∀ b ∈ B, (∏ p ∈ U, p) < b) :
    U.card + A.length + B.length + 1 ≤ T.card := by
  obtain ⟨V, hV, hCard, _⟩ := seed_block_factors hU hT hr hrA hrB hDvd hA hB
  have hSize := Finset.card_le_card hV
  rw [hCard] at hSize
  have hTotal := card_seed_complement hU hr
  omega

/-- At saturation, each exterior prime other than `r` divides a seed block. -/
theorem seed_blocks_cover_of_saturation {T U : Finset ℕ} {r : ℕ} {A B : List ℕ}
    (hU : U ⊆ T) (hT : ∀ p ∈ T, p.Prime) (hr : r ∈ T \ U)
    (hrA : ¬ r ∣ A.prod) (hrB : ¬ r ∣ B.prod)
    (hDvd : A.prod * B.prod ∣ ∏ p ∈ T, p)
    (hA : ∀ a ∈ A, (∏ p ∈ U, p) < a) (hB : ∀ b ∈ B, (∏ p ∈ U, p) < b)
    (hSat : T.card ≤ U.card + A.length + B.length + 1) :
    ∀ p ∈ T.erase r \ U, p ∣ A.prod * B.prod := by
  obtain ⟨V, hV, hCard, hFactors⟩ := seed_block_factors hU hT hr hrA hrB hDvd hA hB
  have hTotal := card_seed_complement hU hr
  have hCover : V = T.erase r \ U := Finset.eq_of_subset_of_card_le hV (by omega)
  rw [← hCover]
  exact hFactors

end OMA.Erdos1052Z11SeedBlockBudget
