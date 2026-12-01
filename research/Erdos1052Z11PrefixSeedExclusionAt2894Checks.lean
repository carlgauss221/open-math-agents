import Erdos1052Z11NearPrefixSeedsBelow2764
import Erdos1052Z11EarlyFarSeedPrefixExclusion
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11PrefixSeedExclusionAt2894

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private earlyBinaryCell from Erdos1052Z11EarlyNearSeedPrefixExclusion

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 18000

/-- The indices outside the previously checked early and 2558 catalogs. -/
def additionalBinaryHalvesAt2894 : List ℕ :=
  [4019, 7433, 7529, 7561, 7691, 7699, 7817, 7873, 8089, 8171]

private theorem additional_binary_half_prime_odd {s : ℕ} (hs : s ∈ additionalBinaryHalvesAt2894) :
    s.Prime ∧ Odd s := by
  simp only [additionalBinaryHalvesAt2894, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel⟩

private def elevenPrefixCell (p : ℕ) : Bool :=
  if (p - 1) % (4 * 1447) = 0 then decide ((1 + (11 : ℕ) ^ 2894) % p ≠ 0) else true

def prefixSeedCell (p : ℕ) : Bool :=
  (decide (61 < p) && elevenPrefixCell p) && additionalBinaryHalvesAt2894.all (earlyBinaryCell p)

def prefixTreeSeedCheck (tree : CoreTree) : Bool := tree.toList.all prefixSeedCell

theorem cell_of_tree_check {tree : CoreTree} {p : ℕ}
    (hCheck : prefixTreeSeedCheck tree = true) (hp : p ∈ tree.toList) :
    prefixSeedCell p = true :=
  List.all_eq_true.mp hCheck p hp

theorem branch_check_of_checks {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeSeedCheck left = true) (hRight : prefixTreeSeedCheck right = true) :
    prefixTreeSeedCheck (.branch size pivot left right) = true := by
  change (left.toList ++ right.toList).all prefixSeedCell = true
  rw [List.all_append, show left.toList.all prefixSeedCell = true from hLeft,
    show right.toList.all prefixSeedCell = true from hRight]
  rfl

theorem additional_binary_not_dvd_of_cell {p s : ℕ}
    (hCell : prefixSeedCell p = true) (hs : s ∈ additionalBinaryHalvesAt2894) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hsPrime, hsOdd⟩ := additional_binary_half_prime_odd hs
  obtain ⟨hFirst, hBinary⟩ := Bool.and_eq_true_iff.mp hCell
  have hpLo : 61 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp hFirst).1
  have hCheck := List.all_eq_true.mp hBinary s hs
  have hm4 : (2 * s) % 4 = 2 := by
    have := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime (by omega) hsPrime hsOdd hRaw)
  rw [earlyBinaryCell, if_pos hOrder] at hCheck
  exact (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

theorem eleven_not_dvd_of_cell {p : ℕ} (hCell : prefixSeedCell p = true) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ 2894) / 122 := by
  obtain ⟨hFirst, _⟩ := Bool.and_eq_true_iff.mp hCell
  obtain ⟨hLow, hCheck⟩ := Bool.and_eq_true_iff.mp hFirst
  have hpLo : 61 < p := of_decide_eq_true hLow
  intro hDvd
  have hRaw : p ∣ 1 + (11 : ℕ) ^ (2 * 1447) :=
    hDvd.trans (Nat.div_dvd_of_dvd (by decide +kernel))
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime hpLo (by norm_num) (by decide) hRaw)
  rw [elevenPrefixCell, if_pos hOrder] at hCheck
  exact (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

end OMA.Erdos1052Z11PrefixSeedExclusionAt2894
