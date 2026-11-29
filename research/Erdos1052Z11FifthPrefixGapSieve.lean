import Erdos1052Z11FourthPrefixGapSieve
import Erdos1052Z11FifthExteriorCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthPrefixGapSieve

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts tripleProducts)
open private coreWeight core_weight_eq from Erdos1052Z11FourthPrefixGapSieve
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 26000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 512

private def seedNum : ℕ := (2 ^ 382 + 1) * (11 ^ 78 + 1)
private def seedDen : ℕ := 2 ^ 382 * 11 ^ 78
private def capNum : ℕ := 2 * 10 ^ 24 - 6
private def capDen : ℕ := 10 ^ 24

private def scaledNum (A : ℕ) : ℕ := seedNum * capDen * A
private def scaledDen (B : ℕ) : ℕ := seedDen * capNum * B

private def fourProducts (b p q r s : ℕ) : ℕ × ℕ :=
  ((tripleProducts b p q r).1 * (s + 1), (tripleProducts b p q r).2 * s)

private def integerGap (A B t : ℕ) : Prop :=
  2 * (B * t) ≤ A * (t + 1) ∨ scaledNum A * (t + 1) ≤ scaledDen B * t

private theorem integer_gap_of_thresholds {A B t : ℕ} (hFour : A < 2 * B)
    (h : t ≤ A / (2 * B - A) ∨
      (0 < scaledDen B - scaledNum A ∧ (scaledNum A - 1) / (scaledDen B - scaledNum A) < t)) :
    integerGap A B t := by
  rcases h with hUpper | ⟨hDiff, hLower⟩
  · have hMul := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hFour)).mp hUpper
    have hSum : 2 * B = A + (2 * B - A) := by omega
    left
    calc
      2 * (B * t) = (A + (2 * B - A)) * t := by rw [← hSum]; ring
      _ = A * t + t * (2 * B - A) := by ring
      _ ≤ A * t + A := Nat.add_le_add_left hMul _
      _ = A * (t + 1) := by ring
  · have hPred := (Nat.div_lt_iff_lt_mul hDiff).mp hLower
    have hMul : scaledNum A ≤ t * (scaledDen B - scaledNum A) := by omega
    have hSum : scaledDen B = scaledNum A + (scaledDen B - scaledNum A) := by omega
    right
    calc
      scaledNum A * (t + 1) = scaledNum A * t + scaledNum A := by ring
      _ ≤ scaledNum A * t + t * (scaledDen B - scaledNum A) := Nat.add_le_add_left hMul _
      _ = (scaledNum A + (scaledDen B - scaledNum A)) * t := by ring
      _ = scaledDen B * t := by rw [← hSum]

private theorem rational_gap {A B t : ℕ} (hB : 0 < B) (ht : 0 < t) (hGap : integerGap A B t) :
    2 ≤ ((A * (t + 1) : ℕ) : ℚ) / ((B * t : ℕ) : ℚ) ∨
      seedRatio 382 78 * (((A * (t + 1) : ℕ) : ℚ) / ((B * t : ℕ) : ℚ)) ≤
        2 - 6 / (10 : ℚ) ^ 24 := by
  have hBT : (0 : ℚ) < ((B * t : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hB ht
  rcases hGap with hAbove | hBelow
  · left
    apply (le_div_iff₀ hBT).mpr
    exact_mod_cast hAbove
  · right
    have hSeed : seedRatio 382 78 = (seedNum : ℚ) / seedDen := by decide +kernel
    have hCap : (2 : ℚ) - 6 / (10 : ℚ) ^ 24 = (capNum : ℚ) / capDen := by decide +kernel
    have hSeedDen : (0 : ℚ) < seedDen := by decide
    have hCapDen : (0 : ℚ) < capDen := by decide
    rw [hSeed, hCap, div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos hSeedDen hBT) hCapDen).mpr
    have hCross : (seedNum * (A * (t + 1))) * capDen ≤ capNum * (seedDen * (B * t)) := by
      simpa only [scaledNum, scaledDen, mul_assoc, mul_left_comm, mul_comm] using hBelow
    exact_mod_cast hCross

private theorem weight_ratio {v : ℕ} (hv : 0 < v) : W v = ((v + 1 : ℕ) : ℚ) / v := by
  have hV : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  unfold W
  push_cast
  rw [add_div, div_self hV]

private theorem product_ratio {b p q r s t : ℕ} (hb : b ∈ partners)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s * W t =
      ((((fourProducts b p q r s).1 * (t + 1) : ℕ) : ℚ) /
        (((fourProducts b p q r s).2 * t : ℕ) : ℚ)) := by
  rw [← core_weight_eq hb, weight_ratio hp, weight_ratio hq, weight_ratio hr, weight_ratio hs, weight_ratio ht]
  unfold coreWeight fourProducts tripleProducts
  simp only [Nat.cast_mul, div_mul_div_comm]

section
open private candidateList from Erdos1052Z11Core45FarSieveTable

private def firstList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun p => decide (p < 100000000000000000000))
end

section
open private candidateList from Erdos1052Z11SecondCoreSieve

private def secondList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun q => decide (q < 130000000000000000000))

private def thirdList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun r => decide (r < 200000000000000000000))

private def fourthList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun s => decide (fifthCoreFloor b ≤ s ∧ s < 1300000000000000000000))
end

section
open private candidateList from Erdos1052Z11FifthCoreSieve
open private pairList from Erdos1052Z11FifthSourceSieve

private def fifthList (b : ℕ) : List ℕ :=
  (candidateList b ++ (pairList b).map Prod.snd).filter (fun t => decide (t < 18000000000000000000000))
end

private theorem fifth_list_eq {b : ℕ} (hb : b ∈ partners) :
    (fifthList b).toFinset = (fifthCandidates b).filter (fun t => t < 18000000000000000000000) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private def disjointSuccessors (b p q r s t : ℕ) : Prop :=
  ∀ c ∈ free b, ∀ x ∈ ({p, q, r, s, t} : Finset ℕ), ∀ y ∈ ({p, q, r, s, t} : Finset ℕ),
    c ∣ x + 1 → c ∣ y + 1 → x = y

private instance (b p q r s t : ℕ) : Decidable (disjointSuccessors b p q r s t) := by
  unfold disjointSuccessors
  infer_instance

private def slice (b p q r s : ℕ) : Bool :=
  if r < s then
    let A := (fourProducts b p q r s).1
    let B := (fourProducts b p q r s).2
    if 2 * B ≤ A then true else
      let high := A / (2 * B - A)
      let step := scaledDen B - scaledNum A
      let low := (scaledNum A - 1) / step
      (fifthList b).all fun t =>
        if s < t then
          decide ((t ≤ high ∨ (0 < step ∧ low < t)) ∨ ¬ disjointSuccessors b p q r s t)
        else true
  else true

private def row (b p q : ℕ) : Bool :=
  if p < q then
    (thirdList b).all fun r => if q < r then (fourthList b).all (slice b p q r) else true
  else true

private theorem row_checked {b : ℕ} (hb : b ∈ partners)
    (i : Fin (firstList b).length) (j : Fin (secondList b).length) :
    row b ((firstList b).get i) ((secondList b).get j) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  all_goals fin_cases i <;> fin_cases j <;> decide +kernel

private theorem integer_gap_of_slice {b p q r s t : ℕ} (hc : slice b p q r s = true)
    (ht : t ∈ fifthList b) (hrs : r < s) (hst : s < t) (hDisjoint : disjointSuccessors b p q r s t) :
    integerGap (fourProducts b p q r s).1 (fourProducts b p q r s).2 t := by
  let A := (fourProducts b p q r s).1
  let B := (fourProducts b p q r s).2
  change integerGap A B t
  by_cases hLarge : 2 * B ≤ A
  · left
    simpa only [mul_assoc] using Nat.mul_le_mul hLarge (Nat.le_succ t)
  · simp only [slice, if_pos hrs, if_neg (show ¬ 2 * (fourProducts b p q r s).2 ≤
        (fourProducts b p q r s).1 from hLarge)] at hc
    have hCell := List.all_eq_true.mp hc t ht
    rw [if_pos hst] at hCell
    have hCheck : (t ≤ A / (2 * B - A) ∨ (0 < scaledDen B - scaledNum A ∧
        (scaledNum A - 1) / (scaledDen B - scaledNum A) < t)) ∨ ¬ disjointSuccessors b p q r s t :=
      of_decide_eq_true hCell
    exact integer_gap_of_thresholds (lt_of_not_ge hLarge) (hCheck.resolve_right (not_not_intro hDisjoint))

/-- The bounded ordered five-prime prefixes have a gap of at least (6/10^{24})
below abundance two whenever the prefix product is less than two. -/
theorem fifth_prefix_gap {b p q r s t : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (htList : t ∈ fifthCandidates b) (hsFloor : fifthCoreFloor b ≤ s)
    (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hpHi : p < 100000000000000000000) (hqHi : q < 130000000000000000000)
    (hrHi : r < 200000000000000000000) (hsHi : s < 1300000000000000000000)
    (htHi : t < 18000000000000000000000)
    (hDisjoint : ∀ c ∈ free b, ∀ x ∈ ({p, q, r, s, t} : Finset ℕ), ∀ y ∈ ({p, q, r, s, t} : Finset ℕ),
      c ∣ x + 1 → c ∣ y + 1 → x = y) :
    2 ≤ (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s * W t ∨
      seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s * W t ≤
        2 - 6 / (10 : ℚ) ^ 24 := by
  obtain ⟨hPairCases, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProduct, hCompatible⟩ := Finset.mem_filter.mp hPairCases
  obtain ⟨hpFar, hqSecond⟩ := Finset.mem_product.mp hProduct
  have hpq := (show compatible b p q from hCompatible).1
  have hp : p ∈ firstList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hpFar, decide_eq_true hpHi⟩
  have hq : q ∈ secondList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hqSecond, decide_eq_true hqHi⟩
  have hr : r ∈ thirdList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hrList, decide_eq_true hrHi⟩
  have hs : s ∈ fourthList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hsList).1, decide_eq_true ⟨hsFloor, hsHi⟩⟩
  have ht : t ∈ fifthList b :=
    List.mem_toFinset.mp ((fifth_list_eq hb).symm ▸ Finset.mem_filter.mpr ⟨htList, htHi⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hq
  have hRow := row_checked hb i j
  rw [hi, hj] at hRow
  simp only [row, if_pos hpq] at hRow
  have hSlice := List.all_eq_true.mp hRow r hr
  rw [if_pos hqr] at hSlice
  have hInteger := integer_gap_of_slice (List.all_eq_true.mp hSlice s hs) ht hrs hst hDisjoint
  have hpPos : 0 < p := (by decide : 0 < 58922351164924629223).trans_le (far_floor b hb p hpFar)
  have hqPos := hpPos.trans hpq
  have hrPos := hqPos.trans hqr
  have hsPos := hrPos.trans hrs
  have htPos := hsPos.trans hst
  have hCorePos : 0 < (coreProducts b).2 := by
    have hCheck : ∀ b ∈ partners, 0 < (coreProducts b).2 := by decide +kernel
    exact hCheck b hb
  have hDen : 0 < (fourProducts b p q r s).2 :=
    mul_pos (mul_pos (mul_pos (mul_pos hCorePos hpPos) hqPos) hrPos) hsPos
  have hGap := rational_gap hDen htPos hInteger
  rw [← product_ratio hb hpPos hqPos hrPos hsPos htPos] at hGap
  simpa only [mul_assoc] using hGap

end OMA.Erdos1052Z11FifthPrefixGapSieve
