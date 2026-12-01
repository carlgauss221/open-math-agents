import Erdos1052Z11FarFirstSixWeightBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFirstSixFloorsAt264

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open private suffixCap thirdCaps fourthCaps sixthCaps step_weight_le stage_check_of_accepted
  third_checks fourth_checks fifth_checks sixth_checks partnerRows partner_row_mem
  firstRows thirdRows first_row_mem third_row_mem fourth_row_mem fifth_row_mem sixth_row_mem
  from Erdos1052Z11FarFirstSixWeightBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private theorem low_pair_checked :
    (partnerRows.all fun b => (firstRows b).all fun p => (thirdRows b).all fun q =>
      decide (p < q → q < 900000000000000000000 →
        (p < 117845041088275939327 ∨ q < 222800780807521697791) →
        padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + suffixCap thirdCaps q ≤ 254)) = true := by
  decide +kernel

private theorem low_third_checked :
    (partnerRows.all fun b =>
      ((firstRows b).filter fun p => decide (117845041088275939327 ≤ p)).all fun p =>
        ((thirdRows b).filter fun q =>
          decide (222800780807521697791 ≤ q ∧ q < 383634630657928331263)).all fun q =>
          ((thirdRows b).filter fun r => decide (r < 383634630657928331263)).all fun r =>
            decide (p < q → q < r →
              padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
                  suffixCap fourthCaps r ≤ 263)) = true := by
  decide +kernel

/-- A first-six binary successor weight of at least 264 places all three
initial exterior primes above their respective floors. -/
theorem far_first_six_floors_at_264 {b p q r s t u : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hr : r ∈ secondCandidates b)
    (hs : s ∈ shortFourthCandidates b) (ht : t ∈ fifthCandidates b) (hu : u ∈ sixthCandidates b)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (huHi : u < 10 ^ 26)
    (hWeight : 264 ≤ padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
      padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1)) :
    117845041088275939327 ≤ p ∧ 222800780807521697791 ≤ q ∧ 383634630657928331263 ≤ r := by
  obtain ⟨hIndependent, hpBound, hqBound⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFar : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hp, hpBound⟩
  have hpRow := first_row_mem hpFar
  have hqRow := third_row_mem hq
  have hrRow := third_row_mem hr
  have htHi := htu.trans huHi
  have hsHi := hst.trans htHi
  have hrHi := hrs.trans hsHi
  have hThird := step_weight_le (stage_check_of_accepted third_checks hb hrRow hrHi) hqr
  have hFourth := step_weight_le (stage_check_of_accepted fourth_checks hb (fourth_row_mem hs) hsHi) hrs
  have hFifth := step_weight_le (stage_check_of_accepted fifth_checks hb (fifth_row_mem ht) htHi) hst
  have hSixth := step_weight_le (stage_check_of_accepted sixth_checks hb (sixth_row_mem hu) huHi) htu
  change padicValNat 2 (u + 1) + 0 ≤ suffixCap sixthCaps t at hSixth
  have hAfterThird :
      padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) ≤ suffixCap fourthCaps r := by
    omega
  have hAfterSecond :
      padicValNat 2 (r + 1) + padicValNat 2 (s + 1) + padicValNat 2 (t + 1) +
        padicValNat 2 (u + 1) ≤ suffixCap thirdCaps q := by
    omega
  have hPairFloors : 117845041088275939327 ≤ p ∧ 222800780807521697791 ≤ q := by
    by_contra hFloors
    have hLow : p < 117845041088275939327 ∨ q < 222800780807521697791 := by omega
    have hProfile := List.all_eq_true.mp low_pair_checked b (partner_row_mem hb)
    have hForFirst := List.all_eq_true.mp hProfile p hpRow
    have hBound := of_decide_eq_true (List.all_eq_true.mp hForFirst q hqRow) hpq hqBound hLow
    omega
  obtain ⟨hpFloor, hqFloor⟩ := hPairFloors
  refine ⟨hpFloor, hqFloor, ?_⟩
  by_contra! hrLow
  have hpFiltered : p ∈ (firstRows b).filter
      (fun a => decide (117845041088275939327 ≤ a)) :=
    List.mem_filter.mpr ⟨hpRow, decide_eq_true hpFloor⟩
  have hqFiltered : q ∈ (thirdRows b).filter
      (fun a => decide (222800780807521697791 ≤ a ∧ a < 383634630657928331263)) :=
    List.mem_filter.mpr ⟨hqRow, decide_eq_true ⟨hqFloor, hqr.trans hrLow⟩⟩
  have hrFiltered : r ∈ (thirdRows b).filter
      (fun a => decide (a < 383634630657928331263)) :=
    List.mem_filter.mpr ⟨hrRow, decide_eq_true hrLow⟩
  have hProfile := List.all_eq_true.mp low_third_checked b (partner_row_mem hb)
  have hForFirst := List.all_eq_true.mp hProfile p hpFiltered
  have hForSecond := List.all_eq_true.mp hForFirst q hqFiltered
  have hBound := of_decide_eq_true (List.all_eq_true.mp hForSecond r hrFiltered) hpq hqr
  omega

#print axioms far_first_six_floors_at_264

end OMA.Erdos1052Z11FarFirstSixFloorsAt264
