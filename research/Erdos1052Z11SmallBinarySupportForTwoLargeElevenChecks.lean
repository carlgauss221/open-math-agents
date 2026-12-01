import Erdos1052Z11EarlyFarSeedPrefixExclusion
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private earlyBinaryIndices early_binary_indices_eq earlyBinaryCell
  from Erdos1052Z11EarlyNearSeedPrefixExclusion

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8000

def twoLargeElevenBinaryHalves : List ℕ :=
  [2657, 2659, 2939, 2953, 2963, 2969, 2971, 3001, 3011, 3019, 3041, 3049]

def additionalBinaryHalves : List ℕ := [2939, 2953, 2963, 2969, 3001, 3019, 3049]

theorem two_large_eleven_binary_half_cases {s : ℕ} (hs : s ∈ twoLargeElevenBinaryHalves) :
    s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∨
      s ∈ additionalBinaryHalves := by
  have h : s ∈ earlyBinaryIndices ∨ s ∈ additionalBinaryHalves :=
    (by decide +kernel : ∀ t ∈ twoLargeElevenBinaryHalves,
      t ∈ earlyBinaryIndices ∨ t ∈ additionalBinaryHalves) s hs
  exact h.imp (fun hsEarly => early_binary_indices_eq ▸ List.mem_toFinset.mpr hsEarly) id

private theorem additional_binary_half_prime_odd {s : ℕ} (hs : s ∈ additionalBinaryHalves) :
    s.Prime ∧ Odd s := by
  simp only [additionalBinaryHalves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel⟩

def binaryPrefixCell (p : ℕ) : Bool :=
  decide (5 < p) && additionalBinaryHalves.all (earlyBinaryCell p)

def binaryPrefixTreeCheck : CoreTree → Bool
  | .leaf values => values.all binaryPrefixCell
  | .branch _ _ left right => binaryPrefixTreeCheck left && binaryPrefixTreeCheck right

theorem binary_prefix_cell_of_tree {tree : CoreTree} (hCheck : binaryPrefixTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : binaryPrefixCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    exact (List.mem_append.mp hp).elim (ihLeft hLeft) (ihRight hRight)

theorem binary_prefix_branch_of_checks {size pivot : ℕ} {left right : CoreTree}
    (hLeft : binaryPrefixTreeCheck left = true) (hRight : binaryPrefixTreeCheck right = true) :
    binaryPrefixTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

theorem additional_binary_not_dvd_of_cell {p s : ℕ}
    (hCell : binaryPrefixCell p = true) (hs : s ∈ additionalBinaryHalves) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hsPrime, hsOdd⟩ := additional_binary_half_prime_odd hs
  obtain ⟨hPos, hAll⟩ := Bool.and_eq_true_iff.mp hCell
  have hpLo : 5 < p := of_decide_eq_true hPos
  have hCheck := List.all_eq_true.mp hAll s hs
  have hm4 : (2 * s) % 4 = 2 := by
    have := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime hpLo hsPrime hsOdd hRaw)
  rw [earlyBinaryCell, if_pos hOrder] at hCheck
  exact (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

end OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven
