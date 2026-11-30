import Erdos1052Z11NearEightCatalogData
import Erdos1052Z11NearEighthSourceOrderCheck
import Erdos1052Z11NearPrimeShapeCatalogGenerator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighthMixedPrimeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeTree nearEightPrimeList)
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator
  (nearPrimeShapeCandidatesWithBits near_prime_shape_candidate_mem_with_bits)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open private mixedFactors mixed_factor_in_list from Erdos1052Z11NearEighthSourceOrderCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

private theorem mixed_parent_in_prefix {d f : ℕ} (hd : d ∈ nearSevenPrimeList)
    (hf : f ∈ mixedFactors) (hFit : 2 * (d * f) ≤ 301 * 10 ^ 29) :
    d ∈ nearSevenPrimeList.take 52 := by
  have hfLo : 907039141 ≤ f :=
    (by decide +kernel : ∀ q ∈ mixedFactors, 907039141 ≤ q) f hf
  have hdFit : d * (2 * 907039141) ≤ 301 * 10 ^ 29 := calc
    d * (2 * 907039141) = 2 * (d * 907039141) := by ac_rfl
    _ ≤ 2 * (d * f) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfLo)
    _ ≤ 301 * 10 ^ 29 := hFit
  have hdHi := (Nat.le_div_iff_mul_le (by decide : 0 < (2 * 907039141 : ℕ))).mpr hdFit
  have hOutside : (nearSevenPrimeList.drop 52).all
      (fun p => decide ((301 * 10 ^ 29) / (2 * 907039141) < p)) = true := by
    decide +kernel
  have hdSplit : d ∈ nearSevenPrimeList.take 52 ++ nearSevenPrimeList.drop 52 := by
    simpa only [List.take_append_drop] using hd
  rcases List.mem_append.mp hdSplit with hPrefix | hTail
  · exact hPrefix
  · exact ((of_decide_eq_true (List.all_eq_true.mp hOutside d hTail)).not_ge hdHi).elim

private def mixedCatalogRowCheck (d : ℕ) : Bool :=
  mixedFactors.all fun f =>
    (nearPrimeShapeCandidatesWithBits 105 (301 * 10 ^ 29) 2 (d * f)).all
      nearEightPrimeTree.contains

private theorem mixed_rows_000_checked :
    (nearSevenPrimeList.take 8).all mixedCatalogRowCheck = true := by
  decide +kernel

private theorem mixed_rows_008_checked :
    ((nearSevenPrimeList.drop 8).take 8).all mixedCatalogRowCheck = true := by
  decide +kernel

private theorem mixed_rows_016_checked :
    ((nearSevenPrimeList.drop 16).take 11).all mixedCatalogRowCheck = true := by
  decide +kernel

private theorem mixed_rows_027_checked :
    ((nearSevenPrimeList.drop 27).take 25).all mixedCatalogRowCheck = true := by
  decide +kernel

private theorem mixed_checked_take_add {i j : ℕ}
    (hHead : (nearSevenPrimeList.take i).all mixedCatalogRowCheck = true)
    (hTail : ((nearSevenPrimeList.drop i).take j).all mixedCatalogRowCheck = true) :
    (nearSevenPrimeList.take (i + j)).all mixedCatalogRowCheck = true := by
  rw [List.take_add, List.all_append, hHead, hTail]
  rfl

private theorem mixed_catalog_checked :
    (nearSevenPrimeList.take 52).all mixedCatalogRowCheck = true :=
  mixed_checked_take_add
    (mixed_checked_take_add
      (mixed_checked_take_add mixed_rows_000_checked mixed_rows_008_checked)
      mixed_rows_016_checked)
    mixed_rows_027_checked

/-- An eighth exterior prime supplied by an earlier exterior and a small free
core factor occurs in the common catalog. -/
theorem near_eighth_mixed_candidate_mem {b c w d f a j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hwPrime : w.Prime)
    (hwLo : 58922351164924629223 ≤ w) (hwHi : w < 301 * 10 ^ 29)
    (hd : d ∈ nearSevenPrimeList) (hf : f ∈ availableFactors b c) (hfHi : f ≤ 165030587263)
    (ha : 1 ≤ a) (hj : j ≤ 2) (hShape : w + 1 = 2 ^ a * 11 ^ j * d * f) :
    w ∈ nearEightPrimeList := by
  have hfList := mixed_factor_in_list hb hc hf hfHi
  have haPow : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hjPow : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hLower : (2 : ℕ) ≤ 2 ^ a * 11 ^ j := calc
    2 ≤ 2 ^ a := haPow
    _ = 2 ^ a * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ a * 11 ^ j := Nat.mul_le_mul_left _ hjPow
  have hShape' : w + 1 = 2 ^ a * 11 ^ j * (d * f) := by
    simpa only [mul_assoc] using hShape
  have hFit : 2 * (d * f) ≤ 301 * 10 ^ 29 := calc
    2 * (d * f) ≤ 2 ^ a * 11 ^ j * (d * f) := Nat.mul_le_mul_right _ hLower
    _ = w + 1 := hShape'.symm
    _ ≤ 301 * 10 ^ 29 := Nat.succ_le_of_lt hwHi
  have hdList := mixed_parent_in_prefix hd hfList hFit
  have hRow := List.all_eq_true.mp mixed_catalog_checked d hdList
  have hCell := List.all_eq_true.mp hRow f hfList
  have hwCandidate := near_prime_shape_candidate_mem_with_bits hwPrime hwLo hwHi
    (by decide +kernel : 301 * (10 : ℕ) ^ 29 ≤ 2 ^ 105) ha hj hShape'
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hCell w hwCandidate)

#print axioms near_eighth_mixed_candidate_mem

end OMA.Erdos1052Z11NearEighthMixedPrimeCatalog
