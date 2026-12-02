import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Batteries.Tactic.OpenPrivate

/-! Nondivisibility of the remaining normalized eleven seeds by the prefix catalogs. -/

namespace OMA.Erdos1052Z11RemainingWindowSeedPrefixChecks

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

private def remainingExponents : List ℕ := [3242, 3338, 3398, 3466, 3494]

private def normalizedSeed (e : ℕ) : ℕ := (1 + 11 ^ e) / 122

private def remainingSeedProduct : ℕ := (remainingExponents.map normalizedSeed).prod

private def prefixPrimeCheck (p : ℕ) : Bool :=
  decide (remainingSeedProduct % p ≠ 0)

private theorem not_dvd_of_checked_prime {e p : ℕ} (he : e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ))
    (h : prefixPrimeCheck p = true) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
  intro hDvd
  have hMember : normalizedSeed e ∈ remainingExponents.map normalizedSeed :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  have hProduct : p ∣ remainingSeedProduct := hDvd.trans (List.dvd_prod hMember)
  exact of_decide_eq_true h (Nat.dvd_iff_mod_eq_zero.mp hProduct)

/-- Normalization and membership in the verified prime half-index window. -/
theorem remaining_eleven_exponent_data {e : ℕ} (he : e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ)) :
    122 ∣ 1 + 11 ^ e ∧ (e / 2).Prime ∧ 191 ≤ e / 2 ∧ e / 2 ≤ 62317 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem far_prefix_checked : farNinePrimeList.all prefixPrimeCheck = true := by
  decide +kernel

/-- Every entry of the far prefix catalog avoids all normalized eleven seeds in the window. -/
theorem far_prefix_not_dvd_eleven_in_remaining_window {e p : ℕ} (he : e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ))
    (hp : p ∈ farNinePrimeList) : ¬ p ∣ (1 + 11 ^ e) / 122 :=
  not_dvd_of_checked_prime he (List.all_eq_true.mp far_prefix_checked p hp)

private def prefixTreeCheck : CoreTree → Bool
  | .leaf values => values.all prefixPrimeCheck
  | .branch _ _ left right => prefixTreeCheck left && prefixTreeCheck right

private theorem checked_prime_of_tree {tree : CoreTree} (hCheck : prefixTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : prefixPrimeCheck p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem checked_prefix_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeCheck left = true) (hRight : prefixTreeCheck right = true) :
    prefixTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem near_part_1_checked : prefixTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem near_part_2_checked : prefixTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem near_part_3_checked : prefixTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem near_part_4_checked : prefixTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem near_part_5_checked : prefixTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem near_part_6_checked : prefixTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem near_part_7_checked : prefixTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem near_part_8_checked : prefixTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem near_tree_checked : prefixTreeCheck nearNinePrimeTree = true := by
  unfold nearNinePrimeTree
  exact checked_prefix_branch
    (checked_prefix_branch
      (checked_prefix_branch near_part_1_checked near_part_2_checked)
      (checked_prefix_branch near_part_3_checked near_part_4_checked))
    (checked_prefix_branch
      (checked_prefix_branch near_part_5_checked near_part_6_checked)
      (checked_prefix_branch near_part_7_checked near_part_8_checked))

private theorem close_primes_checked : ∀ p ∈ closePrimes, prefixPrimeCheck p = true := by
  decide +kernel

/-- The close primes and the near prefix catalog avoid all normalized eleven seeds in the window. -/
theorem near_prefix_not_dvd_eleven_in_remaining_window {e p : ℕ} (he : e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ))
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) : ¬ p ∣ (1 + 11 ^ e) / 122 :=
  not_dvd_of_checked_prime he
    (hp.elim (close_primes_checked p) (checked_prime_of_tree near_tree_checked))

#print axioms remaining_eleven_exponent_data
#print axioms far_prefix_not_dvd_eleven_in_remaining_window
#print axioms near_prefix_not_dvd_eleven_in_remaining_window

end OMA.Erdos1052Z11RemainingWindowSeedPrefixChecks
