import Erdos1052Z11NearSevenCatalogData
import Erdos1052Z11NearSeventhSourceOrderCheck
import Erdos1052Z11NearPrimeShapeCatalogGenerator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSeventhMixedPrimeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeList)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeTree nearSevenPrimeList)
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator
  (nearPrimeShapeCandidates near_prime_shape_candidate_mem)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open private mixedFactors mixed_factor_in_list from Erdos1052Z11NearSeventhSourceOrderCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

private theorem mixed_parent_in_prefix {d f : ℕ} (hd : d ∈ nearSixPrimeList)
    (hf : f ∈ mixedFactors) (hFit : 2 * (d * f) ≤ 1191 * 10 ^ 27) :
    d ∈ nearSixPrimeList.take 19 := by
  have hfLo : 907039141 ≤ f :=
    (by decide +kernel : ∀ q ∈ mixedFactors, 907039141 ≤ q) f hf
  have hdFit : d * (2 * 907039141) ≤ 1191 * 10 ^ 27 := calc
    d * (2 * 907039141) = 2 * (d * 907039141) := by ac_rfl
    _ ≤ 2 * (d * f) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfLo)
    _ ≤ 1191 * 10 ^ 27 := hFit
  have hdHi := (Nat.le_div_iff_mul_le (by decide : 0 < (2 * 907039141 : ℕ))).mpr hdFit
  have hOutside : (nearSixPrimeList.drop 19).all
      (fun p => decide (656531755998388607576 < p)) = true := by
    decide +kernel
  have hdSplit : d ∈ nearSixPrimeList.take 19 ++ nearSixPrimeList.drop 19 := by
    simpa only [List.take_append_drop] using hd
  rcases List.mem_append.mp hdSplit with hPrefix | hTail
  · exact hPrefix
  · exact ((of_decide_eq_true (List.all_eq_true.mp hOutside d hTail)).not_ge
      (show d ≤ 656531755998388607576 from hdHi)).elim

private theorem mixed_catalog_checked :
    (nearSixPrimeList.take 19).all (fun d => mixedFactors.all fun f =>
      (nearPrimeShapeCandidates (1191 * 10 ^ 27) 1 (d * f)).all nearSevenPrimeTree.contains)
      = true := by
  decide +kernel

/-- A seventh exterior prime supplied by an earlier exterior and a small free
core factor occurs in the common catalog. -/
theorem near_seventh_mixed_candidate_mem {b c v d f a j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hvPrime : v.Prime)
    (hvLo : 58922351164924629223 ≤ v) (hvHi : v < 1191 * 10 ^ 27)
    (hd : d ∈ nearSixPrimeList) (hf : f ∈ availableFactors b c) (hfHi : f ≤ 3429742051)
    (ha : 1 ≤ a) (hj : j ≤ 1) (hShape : v + 1 = 2 ^ a * 11 ^ j * d * f) :
    v ∈ nearSevenPrimeList := by
  have hfList := mixed_factor_in_list hb hc hf hfHi
  have haPow : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hjPow : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hLower : (2 : ℕ) ≤ 2 ^ a * 11 ^ j := calc
    2 ≤ 2 ^ a := haPow
    _ = 2 ^ a * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ a * 11 ^ j := Nat.mul_le_mul_left _ hjPow
  have hShape' : v + 1 = 2 ^ a * 11 ^ j * (d * f) := by
    simpa only [mul_assoc] using hShape
  have hFit : 2 * (d * f) ≤ 1191 * 10 ^ 27 := calc
    2 * (d * f) ≤ 2 ^ a * 11 ^ j * (d * f) := Nat.mul_le_mul_right _ hLower
    _ = v + 1 := hShape'.symm
    _ ≤ 1191 * 10 ^ 27 := Nat.succ_le_of_lt hvHi
  have hdList := mixed_parent_in_prefix hd hfList hFit
  have hRow := List.all_eq_true.mp mixed_catalog_checked d hdList
  have hCell := List.all_eq_true.mp hRow f hfList
  have hvCandidate := near_prime_shape_candidate_mem hvPrime hvLo hvHi le_rfl ha hj hShape'
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hCell v hvCandidate)

#print axioms near_seventh_mixed_candidate_mem

end OMA.Erdos1052Z11NearSeventhMixedPrimeCatalog
