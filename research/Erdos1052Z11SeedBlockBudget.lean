import Erdos1052Z11SeparateListFactorsOutsidePrefix

namespace OMA.Erdos1052Z11SeedBlockBudget

open scoped BigOperators
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)

set_option maxHeartbeats 1200000

/-- Disjoint seed blocks larger than the prefix product consume distinct
places outside the prefix and the designated nonseed prime. -/
theorem seed_block_budget {T U : Finset ℕ} {r : ℕ} {A B : List ℕ}
    (hU : U ⊆ T) (hT : ∀ p ∈ T, p.Prime) (hr : r ∈ T \ U)
    (hrA : ¬ r ∣ A.prod) (hrB : ¬ r ∣ B.prod)
    (hDvd : A.prod * B.prod ∣ ∏ p ∈ T, p)
    (hA : ∀ a ∈ A, (∏ p ∈ U, p) < a) (hB : ∀ b ∈ B, (∏ p ∈ U, p) < b) :
    U.card + A.length + B.length + 1 ≤ T.card := by
  obtain ⟨hrT, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hErase : U ⊆ T.erase r := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨fun hEq => hrOut (hEq ▸ hp), hU hp⟩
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
  obtain ⟨V, hV, hCard, _⟩ := separate_list_factors_outside_prefix hErase
    (fun p hp => hT p (Finset.mem_of_mem_erase hp)) hAfterErase hLarge
  have hVCard := Finset.card_le_card hV
  rw [hCard, List.length_append, Finset.card_sdiff_of_subset hErase,
    Finset.card_erase_of_mem hrT] at hVCard
  have hEnough := Finset.card_le_card hErase
  rw [Finset.card_erase_of_mem hrT] at hEnough
  have hPositive : 0 < T.card := Finset.card_pos.mpr ⟨r, hrT⟩
  omega

end OMA.Erdos1052Z11SeedBlockBudget
