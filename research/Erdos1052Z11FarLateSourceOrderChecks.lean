import Erdos1052Z11FarLateSourceOrderNumeric
import Erdos1052Z11FarSevenExteriorCandidates
import Erdos1052Z11FarFourBinaryIndexCatalogs
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11FarLateSourceOrderChecks

open OMA.Erdos1052Z11FarLateSourceOrderNumeric
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarFourBinaryIndexCatalogs
  (farSingleSophieFourBinaryIndices farSingleSophieFourBinaryIndexList
    far_single_sophie_four_binary_index_list_eq)
open OMA.Erdos1052Z11EighthSourceSieve (eighthEarlierCandidates eighthSourcePairs)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open private earlierTable earlier_covered pairTable from Erdos1052Z11EighthSourceSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem raw_earlier_mem {b p : ℕ} (hb : b ∈ partners)
    (hp : p ∈ eighthEarlierCandidates b) : p ∈ earlierTable :=
  (List.mem_filter.mp (List.mem_toFinset.mp (earlier_covered b hb hp))).1

private theorem second_above_cut_covered : ∀ b ∈ partners,
    ∀ p ∈ secondCandidates b, 4700000000000000000000 ≤ p → p ∈ earlierTable := by
  decide +kernel

private theorem far_seven_covered {b p : ℕ} (hb : b ∈ partners)
    (hp : p ∈ farSevenExteriorCandidates b) : p ∈ earlierTable := by
  have hEarly {d : ℕ} (hd : d ∈ earlierCandidates b) : d ∈ earlierTable :=
    raw_earlier_mem hb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hd)))
  have hSecond {d : ℕ} (hd : d ∈ secondCandidates b) : d ∈ earlierTable := by
    by_cases hCut : d < 4700000000000000000000
    · exact hEarly (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, hCut⟩))
    · exact second_above_cut_covered b hb d hd (le_of_not_gt hCut)
  simp only [farSevenExteriorCandidates, Finset.mem_union, or_assoc] at hp
  rcases hp with hFirst | hPair | hThird | hFourth | hFifth | hSixth | hSeventh
  · exact hEarly (Finset.mem_union_left _ (Finset.mem_of_mem_filter _ hFirst))
  · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hPair
    have hIndependent : pq ∈ independentPairs b := (Finset.mem_filter.mp hpq).1
    exact hSecond (Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).2
  · exact hSecond (Finset.mem_of_mem_filter _ hThird)
  · exact hSecond (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hFourth))
  · exact raw_earlier_mem hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_of_mem_filter _ hFifth))))
  · exact raw_earlier_mem hb (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_of_mem_filter _ hSixth)))
  · exact raw_earlier_mem hb (Finset.mem_union_right _ (Finset.mem_of_mem_filter _ hSeventh))

private theorem raw_pair_mem {b d w : ℕ} (hp : (d, w) ∈ eighthSourcePairs b) :
    (d, w) ∈ pairTable :=
  List.mem_toFinset.mp (Finset.mem_of_mem_filter _ hp)

private theorem index_product_eq : farSingleSophieFourBinaryIndexList.prod = indexProduct := by
  decide +kernel

private theorem order_excluded {s p : ℕ} (hs : s ∈ farSingleSophieFourBinaryIndices)
    (hCheck : excludesOrder p = true) : ¬ (4 * s) ∣ p - 1 := by
  rw [← far_single_sophie_four_binary_index_list_eq, List.mem_toFinset] at hs
  intro hd
  have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hd)
  have hGcd : Nat.gcd (p - 1) indexProduct = 1 := of_decide_eq_true (by
    simpa only [excludesOrder, if_pos hFour] using hCheck)
  have hsProduct : s ∣ indexProduct := index_product_eq ▸ List.dvd_prod hs
  have hsGcd := Nat.dvd_gcd ((dvd_mul_left s 4).trans hd) hsProduct
  rw [hGcd, Nat.dvd_one] at hsGcd
  subst s
  exact (by decide : 1 ∉ farSingleSophieFourBinaryIndexList) hs

private theorem foldl_product_mod_eq (xs : List ℕ) (a : ℕ) :
    Nat.ModEq indexProduct
      (xs.foldl (fun acc x => acc * x % indexProduct) a) (a * xs.prod) := by
  induction xs generalizing a with
  | nil => simp [Nat.ModEq]
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.prod_cons, Nat.mul_assoc] using
      (ih ((a * x) % indexProduct)).trans
        ((Nat.mod_modEq (a * x) indexProduct).mul_right xs.prod)

private theorem result_of_check_below {xs : List ℕ} {s p : ℕ}
    (hs : s ∈ farSingleSophieFourBinaryIndices) (hCheck : checkBelow xs = true)
    (hp : p ∈ xs) (hHi : p < 18 * 10 ^ 28) : ¬ (4 * s) ∣ p - 1 := by
  intro hd
  rw [← far_single_sophie_four_binary_index_list_eq, List.mem_toFinset] at hs
  have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hd)
  have hFactor : p - 1 ∈ xs.map orderFactor :=
    List.mem_map.mpr ⟨p, hp, if_pos ⟨hHi, hFour⟩⟩
  have hsProduct : s ∣ indexProduct := index_product_eq ▸ List.dvd_prod hs
  have hsRaw : s ∣ (xs.map orderFactor).prod :=
    ((dvd_mul_left s 4).trans hd).trans (List.dvd_prod hFactor)
  have hMod : Nat.ModEq indexProduct (modularProduct (xs.map orderFactor))
      (xs.map orderFactor).prod := by
    simpa only [modularProduct, Nat.one_mul] using foldl_product_mod_eq (xs.map orderFactor) 1
  have hsReduced : s ∣ modularProduct (xs.map orderFactor) :=
    Nat.modEq_zero_iff_dvd.mp ((hMod.of_dvd hsProduct).trans hsRaw.modEq_zero_nat)
  have hsGcd := Nat.dvd_gcd hsReduced hsProduct
  have hGcd : Nat.gcd (modularProduct (xs.map orderFactor)) indexProduct = 1 :=
    of_decide_eq_true hCheck
  rw [hGcd, Nat.dvd_one] at hsGcd
  subst s
  exact (by decide : 1 ∉ farSingleSophieFourBinaryIndexList) hs

/-- No eighth exterior in the checked source pairs has a surviving binary order. -/
theorem far_eighth_source_order_check {b d w s : ℕ} (hs : s ∈ farSingleSophieFourBinaryIndices)
    (hp : (d, w) ∈ eighthSourcePairs b) : 5 < w ∧ ¬ (4 * s) ∣ w - 1 := by
  obtain ⟨hFloor, hCheck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp eighth_checks (d, w) (raw_pair_mem hp))
  exact ⟨of_decide_eq_true hFloor, order_excluded hs hCheck⟩

/-- A ninth exterior below the cutoff with one of the first seven exterior
sources cannot have the required binary order. -/
theorem far_ninth_early_source_order_check {b d j s : ℕ} (hb : b ∈ partners)
    (hs : s ∈ farSingleSophieFourBinaryIndices) (hd : d ∈ farSevenExteriorCandidates b)
    (hj : j ≤ 8) (hyHi : 2 * 11 ^ j * d - 1 < 18 * 10 ^ 28) :
    ¬ (4 * s) ∣ (2 * 11 ^ j * d - 1) - 1 := by
  exact result_of_check_below hs (early_checks ⟨j, by omega⟩)
    (List.mem_map.mpr ⟨d, far_seven_covered hb hd, rfl⟩) hyHi

/-- The same order exclusion holds if the eighth prime supplies the ninth
and itself belongs to the eighth exterior source pairs. -/
theorem far_ninth_eighth_source_order_check {b d w j s : ℕ}
    (hs : s ∈ farSingleSophieFourBinaryIndices) (hp : (d, w) ∈ eighthSourcePairs b)
    (hj : j ≤ 8) (hyHi : 2 * 11 ^ j * w - 1 < 18 * 10 ^ 28) :
    ¬ (4 * s) ∣ (2 * 11 ^ j * w - 1) - 1 := by
  exact result_of_check_below hs (after_eighth_checks ⟨j, by omega⟩)
    (List.mem_map.mpr ⟨(d, w), raw_pair_mem hp, rfl⟩) hyHi

/-- The mixed successor using an early exterior and the small free core prime
also fails the required binary order under the cutoff. -/
theorem far_ninth_mixed_source_order_check {b d s : ℕ} (hb : b ∈ partners)
    (hs : s ∈ farSingleSophieFourBinaryIndices) (hd : d ∈ farSevenExteriorCandidates b)
    (hyHi : 2 * d * 907039141 - 1 < 18 * 10 ^ 28) :
    ¬ (4 * s) ∣ (2 * d * 907039141 - 1) - 1 := by
  exact result_of_check_below hs mixed_checks
    (List.mem_map.mpr ⟨d, far_seven_covered hb hd, rfl⟩) hyHi

#print axioms far_eighth_source_order_check
#print axioms far_ninth_early_source_order_check
#print axioms far_ninth_eighth_source_order_check
#print axioms far_ninth_mixed_source_order_check

end OMA.Erdos1052Z11FarLateSourceOrderChecks
