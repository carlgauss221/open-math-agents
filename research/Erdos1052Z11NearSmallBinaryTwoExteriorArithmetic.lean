import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11NearEighthSourceOrderCheck
import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private mem_take_while_of_sorted from Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic
open private successorCandidate checked_order_forces_residue from Erdos1052Z11NearEighthSourceOrderCheck

private def smallerFactors : List ℕ :=
  nearNinePrimeList.takeWhile (fun d => decide (2 * (d * d) ≤ 10 ^ 45))

private def inverseResidue (M : ℕ) : ℕ := (Nat.gcdA (M % 5114) 5114 % 5114).toNat

private def secondFactorCheck (d M f : ℕ) : Bool :=
  let x := successorCandidate M f
  if d < f ∧ 58922351164924629223 ≤ x ∧ x < 10 ^ 45 then
    decide ((2 ^ 5114 + 1) % x ≠ 0)
  else true

private def rowCheck (bucket : ℕ → List ℕ) (d j : ℕ) : Bool :=
  let M := 11 ^ j * d
  let r := inverseResidue M
  if 2 * 11 ^ j * (d * d) ≤ 10 ^ 45 then
    decide (r < 5114 ∧ (r * M) % 5114 = 1) && (bucket r).all (secondFactorCheck d M)
  else true

/-- Use the order condition to check only the residue class of the larger factor. -/
def nearTwoExteriorCheck (bucket : ℕ → List ℕ) : Bool :=
  smallerFactors.all fun d => (List.range 5).all (rowCheck bucket d)

private theorem near_small_binary_two_exterior_not_dvd_of_lt {bucket : ℕ → List ℕ}
    (hBucket : ∀ f ∈ nearNinePrimeList, f ∈ bucket (f % 5114))
    (hCheck : nearTwoExteriorCheck bucket = true)
    {d f j : ℕ} (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hdf : d < f) (hj : j ≤ 4)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hxHi : 2 * 11 ^ j * (d * f) - 1 < 10 ^ 45)
    (hOrder : (4 * 2557) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ (2 : ℕ) ^ 5114 + 1 := by
  have hCap : 2 * 11 ^ j * (d * f) ≤ 10 ^ 45 := by omega
  have hSquare : 2 * 11 ^ j * (d * d) ≤ 10 ^ 45 :=
    (Nat.mul_le_mul_left (2 * 11 ^ j) (Nat.mul_le_mul_left d hdf.le)).trans hCap
  have hPow : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hScale : 2 ≤ 2 * 11 ^ j := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hPow
  have hSmallSquare : 2 * (d * d) ≤ 10 ^ 45 :=
    (Nat.mul_le_mul_right (d * d) hScale).trans hSquare
  have hSorted : nearNinePrimeList.Pairwise (· < ·) :=
    (CoreTree.valid_spec near_nine_prime_tree_valid).2.1
  have hSmall : d ∈ smallerFactors :=
    mem_take_while_of_sorted
      (fun huv h => (Nat.mul_le_mul_left 2 (Nat.mul_le_mul huv huv)).trans h)
      hSorted hd hSmallSquare
  have hRow := List.all_eq_true.mp (List.all_eq_true.mp hCheck d hSmall) j
    (List.mem_range.mpr (by omega : j < 5))
  unfold rowCheck at hRow
  dsimp only at hRow
  rw [if_pos hSquare] at hRow
  obtain ⟨hInverse, hChecked⟩ := Bool.and_eq_true_iff.mp hRow
  obtain ⟨hInvBound, hInv⟩ := of_decide_eq_true hInverse
  have hxLo' : 58922351164924629223 ≤ successorCandidate (11 ^ j * d) f := by
    simpa only [successorCandidate, Nat.mul_assoc] using hxLo
  have hxHi' : successorCandidate (11 ^ j * d) f < 10 ^ 45 := by
    simpa only [successorCandidate, Nat.mul_assoc] using hxHi
  have hOrder' : (4 * 2557) ∣ successorCandidate (11 ^ j * d) f - 1 := by
    simpa only [successorCandidate, Nat.mul_assoc] using hOrder
  have hfResidue : f % 5114 = inverseResidue (11 ^ j * d) :=
    checked_order_forces_residue (k := 2557) hInvBound hInv hxLo' hOrder'
  have hfBucket := hBucket f hf
  rw [hfResidue] at hfBucket
  have hCheckFactor := List.all_eq_true.mp hChecked f hfBucket
  unfold secondFactorCheck at hCheckFactor
  dsimp only at hCheckFactor
  rw [if_pos ⟨hdf, hxLo', hxHi'⟩] at hCheckFactor
  have hRem := of_decide_eq_true hCheckFactor
  simpa only [Nat.dvd_iff_mod_eq_zero, successorCandidate, Nat.mul_assoc] using hRem

theorem near_small_binary_two_exterior_not_dvd_of_check {bucket : ℕ → List ℕ}
    (hBucket : ∀ f ∈ nearNinePrimeList, f ∈ bucket (f % 5114))
    (hCheck : nearTwoExteriorCheck bucket = true)
    {d f j : ℕ} (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hxHi : 2 * 11 ^ j * (d * f) - 1 < 10 ^ 45)
    (hOrder : (4 * 2557) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ (2 : ℕ) ^ 5114 + 1 := by
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · exact near_small_binary_two_exterior_not_dvd_of_lt hBucket hCheck hd hf hLt hj hxLo hxHi hOrder
  · rw [Nat.mul_comm d f] at hxLo hxHi hOrder ⊢
    exact near_small_binary_two_exterior_not_dvd_of_lt hBucket hCheck hf hd hGt hj hxLo hxHi hOrder

end OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks
