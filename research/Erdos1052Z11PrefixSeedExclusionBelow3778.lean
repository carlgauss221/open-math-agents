import Erdos1052Z11SeedIndexDataBelow3778
import Erdos1052Z11PrefixSeedExclusionBelow3242
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11PrefixSeedExclusionBelow3778

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SeedIndexDataBelow3778
  (elevenHalvesBelow3778 additionalBinaryHalvesBelow3778 binaryHalvesBelow3778)
open OMA.Erdos1052Z11PrefixSeedExclusionBelow3242
  (far_prefix_prime_not_dvd_binary_below_3242 near_prefix_prime_not_dvd_binary_below_3242)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6 nearNinePrimeTreePart7
  nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 22000

private def elevenOrderCell (p t : ℕ) : Bool :=
  if (p - 1) % (4 * t) = 0 then decide ((1 + (11 : ℕ) ^ (2 * t)) % p ≠ 0) else true

private def binaryOrderCell (p s : ℕ) : Bool :=
  if (p - 1) % (4 * s) = 0 then decide (((2 : ℕ) ^ (2 * s) + 1) % p ≠ 0) else true

private def prefixSeedCell (p : ℕ) : Bool :=
  decide (61 < p) &&
    if (p - 1) % 4 = 0 then
      elevenHalvesBelow3778.all (elevenOrderCell p) &&
        additionalBinaryHalvesBelow3778.all (binaryOrderCell p)
    else true

private def prefixTreeSeedCheck (tree : CoreTree) : Bool :=
  tree.toList.all prefixSeedCell

private theorem branch_check_of_checks {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeSeedCheck left = true) (hRight : prefixTreeSeedCheck right = true) :
    prefixTreeSeedCheck (.branch size pivot left right) = true := by
  change (left.toList ++ right.toList).all prefixSeedCell = true
  rw [List.all_append, show left.toList.all prefixSeedCell = true from hLeft,
    show right.toList.all prefixSeedCell = true from hRight]
  rfl

private theorem order_checks_of_prefix_cell {p : ℕ} (hCell : prefixSeedCell p = true)
    (hFour : 4 ∣ p - 1) : elevenHalvesBelow3778.all (elevenOrderCell p) = true ∧
      additionalBinaryHalvesBelow3778.all (binaryOrderCell p) = true := by
  have hChecks := (Bool.and_eq_true_iff.mp hCell).2
  rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hFour)] at hChecks
  exact Bool.and_eq_true_iff.mp hChecks

private theorem eleven_half_prime_odd {t : ℕ} (ht : t ∈ elevenHalvesBelow3778) :
    t.Prime ∧ Odd t := by
  simp only [elevenHalvesBelow3778, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel⟩

private theorem additional_binary_half_prime_odd {s : ℕ} (hs : s ∈ additionalBinaryHalvesBelow3778) :
    s.Prime ∧ Odd s := by
  simp only [additionalBinaryHalvesBelow3778, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel⟩

private theorem eleven_not_dvd_of_prefix_cell {p t : ℕ}
    (hCell : prefixSeedCell p = true) (ht : t ∈ elevenHalvesBelow3778) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 := by
  have hpLo : 61 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp hCell).1
  obtain ⟨htPrime, htOdd⟩ := eleven_half_prime_odd ht
  have h122 := (by decide +kernel : ∀ u ∈ elevenHalvesBelow3778, 122 ∣ 1 + (11 : ℕ) ^ (2 * u)) t ht
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd h122)
  have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime hpLo htPrime htOdd hRaw
  have hChecks := (order_checks_of_prefix_cell hCell ((dvd_mul_right 4 t).trans hOrder)).1
  have hCheck := List.all_eq_true.mp hChecks t ht
  rw [elevenOrderCell, if_pos (Nat.dvd_iff_mod_eq_zero.mp hOrder)] at hCheck
  exact (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

private theorem additional_binary_not_dvd_of_prefix_cell {p s : ℕ}
    (hCell : prefixSeedCell p = true)
    (hs : s ∈ additionalBinaryHalvesBelow3778) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  have hpLo : 61 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp hCell).1
  obtain ⟨hsPrime, hsOdd⟩ := additional_binary_half_prime_odd hs
  have hm4 : (2 * s) % 4 = 2 := by
    have := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime (by omega) hsPrime hsOdd hRaw
  have hChecks := (order_checks_of_prefix_cell hCell ((dvd_mul_right 4 s).trans hOrder)).2
  have hCheck := List.all_eq_true.mp hChecks s hs
  rw [binaryOrderCell, if_pos (Nat.dvd_iff_mod_eq_zero.mp hOrder)] at hCheck
  exact (of_decide_eq_true hCheck) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

private theorem far_checked : prefixTreeSeedCheck farNinePrimeTree = true := by decide +kernel

private theorem close_checked : ∀ p ∈ closePrimes, prefixSeedCell p = true := by decide +kernel

private theorem near_part_1_checked : prefixTreeSeedCheck nearNinePrimeTreePart1 = true := by decide +kernel
private theorem near_part_2_checked : prefixTreeSeedCheck nearNinePrimeTreePart2 = true := by decide +kernel
private theorem near_part_3_checked : prefixTreeSeedCheck nearNinePrimeTreePart3 = true := by decide +kernel
private theorem near_part_4_checked : prefixTreeSeedCheck nearNinePrimeTreePart4 = true := by decide +kernel
private theorem near_part_5_checked : prefixTreeSeedCheck nearNinePrimeTreePart5 = true := by decide +kernel
private theorem near_part_6_checked : prefixTreeSeedCheck nearNinePrimeTreePart6 = true := by decide +kernel
private theorem near_part_7_checked : prefixTreeSeedCheck nearNinePrimeTreePart7 = true := by decide +kernel
private theorem near_part_8_checked : prefixTreeSeedCheck nearNinePrimeTreePart8 = true := by decide +kernel

private theorem near_checked : prefixTreeSeedCheck nearNinePrimeTree = true :=
  branch_check_of_checks (size := 7150) (pivot := 52976280099104918601852716301048997)
    (branch_check_of_checks (size := 3575) (pivot := 155584290694644343131942246416383)
      (branch_check_of_checks (size := 1787) (pivot := 555744822012244173745307767807)
        near_part_1_checked near_part_2_checked)
      (branch_check_of_checks (size := 1788) (pivot := 3919552781254213051187031355534927)
        near_part_3_checked near_part_4_checked))
    (branch_check_of_checks (size := 3575) (pivot := 2759365161742270170970266233944408063)
      (branch_check_of_checks (size := 1787) (pivot := 439898402831351004766838391299663251)
        near_part_5_checked near_part_6_checked)
      (branch_check_of_checks (size := 1788) (pivot := 12820296468332833691689467445196020543)
        near_part_7_checked near_part_8_checked))

private theorem near_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    prefixSeedCell p = true :=
  hCat.elim (close_checked p) (List.all_eq_true.mp near_checked p)

theorem far_prefix_prime_not_dvd_eleven_below_3778 {p t : ℕ}
    (hCat : p ∈ farNinePrimeList) (ht : t ∈ elevenHalvesBelow3778) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 :=
  eleven_not_dvd_of_prefix_cell (List.all_eq_true.mp far_checked p hCat) ht hpPrime

theorem near_prefix_prime_not_dvd_eleven_below_3778 {p t : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (ht : t ∈ elevenHalvesBelow3778)
    (hpPrime : p.Prime) : ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 :=
  eleven_not_dvd_of_prefix_cell (near_cell_of_catalog hCat) ht hpPrime

theorem far_prefix_prime_not_dvd_binary_below_3778 {p s : ℕ}
    (hCat : p ∈ farNinePrimeList) (hs : s ∈ binaryHalvesBelow3778) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases List.mem_append.mp hs with hPrior | hAdditional
  · exact far_prefix_prime_not_dvd_binary_below_3242 hCat hPrior hpPrime
  · exact additional_binary_not_dvd_of_prefix_cell
      (List.all_eq_true.mp far_checked p hCat) hAdditional hpPrime

theorem near_prefix_prime_not_dvd_binary_below_3778 {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ binaryHalvesBelow3778) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases List.mem_append.mp hs with hPrior | hAdditional
  · exact near_prefix_prime_not_dvd_binary_below_3242 hCat hPrior hpPrime
  · exact additional_binary_not_dvd_of_prefix_cell (near_cell_of_catalog hCat) hAdditional hpPrime

#print axioms far_prefix_prime_not_dvd_eleven_below_3778
#print axioms near_prefix_prime_not_dvd_eleven_below_3778
#print axioms far_prefix_prime_not_dvd_binary_below_3778
#print axioms near_prefix_prime_not_dvd_binary_below_3778

end OMA.Erdos1052Z11PrefixSeedExclusionBelow3778
