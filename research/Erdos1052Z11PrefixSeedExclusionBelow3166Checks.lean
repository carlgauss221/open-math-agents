import Erdos1052Z11SeedIndexDataBelow3166
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11Core45SeedSmallOrders
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11PrefixSeedExclusionBelow3166

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SeedIndexDataBelow3166 (elevenHalvesBelow3166 additionalBinaryHalvesBelow3166)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3500

private def elevenOrderCell (p t : ℕ) : Bool :=
  if (p - 1) % (4 * t) = 0 then decide ((1 + (11 : ℕ) ^ (2 * t)) % p ≠ 0) else true

private def binaryOrderCell (p s : ℕ) : Bool :=
  decide ((p - 1) % (4 * s) ≠ 0)

def prefixSeedCellBelow3166 (p : ℕ) : Bool :=
  decide (61 < p) &&
    (elevenHalvesBelow3166.all (elevenOrderCell p) &&
      additionalBinaryHalvesBelow3166.all (binaryOrderCell p))

def prefixTreeSeedCheckBelow3166 (tree : CoreTree) : Bool :=
  tree.toList.all prefixSeedCellBelow3166

theorem branch_check_of_checks_below_3166 {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeSeedCheckBelow3166 left = true)
    (hRight : prefixTreeSeedCheckBelow3166 right = true) :
    prefixTreeSeedCheckBelow3166 (.branch size pivot left right) = true := by
  change (left.toList ++ right.toList).all prefixSeedCellBelow3166 = true
  rw [List.all_append, show left.toList.all prefixSeedCellBelow3166 = true from hLeft,
    show right.toList.all prefixSeedCellBelow3166 = true from hRight]
  rfl

private theorem eleven_half_prime_odd {t : ℕ} (ht : t ∈ elevenHalvesBelow3166) :
    t.Prime ∧ Odd t := by
  simp only [elevenHalvesBelow3166, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel⟩

private theorem additional_binary_half_prime_odd {s : ℕ} (hs : s ∈ additionalBinaryHalvesBelow3166) :
    s.Prime ∧ Odd s := by
  simp only [additionalBinaryHalvesBelow3166, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel⟩

theorem eleven_not_dvd_of_prefix_cell_below_3166 {p t : ℕ}
    (hCell : prefixSeedCellBelow3166 p = true) (ht : t ∈ elevenHalvesBelow3166) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 := by
  obtain ⟨hLow, hChecks⟩ := Bool.and_eq_true_iff.mp hCell
  have hpLo : 61 < p := of_decide_eq_true hLow
  have hCheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hChecks).1 t ht
  obtain ⟨htPrime, htOdd⟩ := eleven_half_prime_odd ht
  have h122 := (by decide +kernel : ∀ u ∈ elevenHalvesBelow3166, 122 ∣ 1 + (11 : ℕ) ^ (2 * u)) t ht
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd h122)
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime hpLo htPrime htOdd hRaw)
  rw [elevenOrderCell, if_pos hOrder] at hCheck
  exact (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

theorem additional_binary_not_dvd_of_prefix_cell_below_3166 {p s : ℕ}
    (hCell : prefixSeedCellBelow3166 p = true)
    (hs : s ∈ additionalBinaryHalvesBelow3166) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hLow, hChecks⟩ := Bool.and_eq_true_iff.mp hCell
  have hpLo : 61 < p := of_decide_eq_true hLow
  have hCheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hChecks).2 s hs
  have hNonzero : (p - 1) % (4 * s) ≠ 0 := of_decide_eq_true hCheck
  obtain ⟨hsPrime, hsOdd⟩ := additional_binary_half_prime_odd hs
  have hm4 : (2 * s) % 4 = 2 := by
    have := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  exact hNonzero (Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime (by omega) hsPrime hsOdd hRaw))

end OMA.Erdos1052Z11PrefixSeedExclusionBelow3166
