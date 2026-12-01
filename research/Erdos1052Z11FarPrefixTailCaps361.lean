import Erdos1052Z11FarPrefixRankData361

namespace OMA.Erdos1052Z11FarPrefixRankData361

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (late_three_weight_le)
open private suffixCap thirdCaps fourthCaps fifthCaps sixthCaps
  step_weight_le stage_check_of_accepted third_checks fourth_checks fifth_checks sixth_checks
  third_row_mem fourth_row_mem fifth_row_mem sixth_row_mem
  from Erdos1052Z11FarFirstSixWeightBounds
open private weight_le_of_no_dvd lateWeightCap late_caps_checked
  from Erdos1052Z11FarNineSmallPrefixWeightChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

private theorem weight_le_late_cap {x : ℕ} (hx : x ∈ farNinePrimeList) :
    padicValNat 2 (x + 1) ≤ lateWeightCap x :=
  weight_le_of_no_dvd (of_decide_eq_true (List.all_eq_true.mp late_caps_checked x hx))

private theorem late_two_weight_le {w y : ℕ} (hw : w ∈ farNinePrimeList)
    (hy : y ∈ farNinePrimeList) (hwy : w < y) :
    padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤ 171 := by
  have hBonus (x k : ℕ) : (if w = x then k else 0) + (if y = x then k else 0) ≤ k := by
    by_cases hwx : w = x
    · have hyx : y ≠ x := fun hEq => hwy.ne (hwx.trans hEq.symm)
      simp [hwx, hyx]
    · by_cases hyx : y = x <;> simp [hwx, hyx]
  have hwBound := weight_le_late_cap hw
  have hyBound := weight_le_late_cap hy
  have h89 := hBonus 618970019642690137449562111 14
  have h82 := hBonus 6436321063628285726135681023 7
  simp only [lateWeightCap] at hwBound hyBound
  omega

private theorem late_one_weight_le {y : ℕ} (hy : y ∈ farNinePrimeList) :
    padicValNat 2 (y + 1) ≤ 89 := by
  have hBound := weight_le_late_cap hy
  unfold lateWeightCap at hBound
  split_ifs at hBound <;> omega

/-- At each selected rank the remaining successor valuations satisfy the cap
used to prune the traversal. -/
theorem far_prefix_tail_caps_361 {b q r s t u v w y : ℕ} (hb : b ∈ partners)
    (hr : r ∈ secondCandidates b) (hs : s ∈ shortFourthCandidates b)
    (ht : t ∈ fifthCandidates b) (hu : u ∈ sixthCandidates b)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huHi : u < 10 ^ 26)
    (hv : v ∈ farNinePrimeList) (hw : w ∈ farNinePrimeList) (hy : y ∈ farNinePrimeList)
    (hvw : v < w) (hwy : w < y) :
    (padicValNat 2 (r + 1) + padicValNat 2 (s + 1) + padicValNat 2 (t + 1) +
      padicValNat 2 (u + 1) + padicValNat 2 (v + 1) + padicValNat 2 (w + 1) +
      padicValNat 2 (y + 1) ≤ farPrefixTailCap361 2 q) ∧
    (padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) +
      padicValNat 2 (v + 1) + padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤
        farPrefixTailCap361 3 r) ∧
    (padicValNat 2 (t + 1) + padicValNat 2 (u + 1) + padicValNat 2 (v + 1) +
      padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤ farPrefixTailCap361 4 s) ∧
    (padicValNat 2 (u + 1) + padicValNat 2 (v + 1) + padicValNat 2 (w + 1) +
      padicValNat 2 (y + 1) ≤ farPrefixTailCap361 5 t) ∧
    (padicValNat 2 (v + 1) + padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤
      farPrefixTailCap361 6 u) ∧
    (padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ≤ farPrefixTailCap361 7 v) ∧
    padicValNat 2 (y + 1) ≤ farPrefixTailCap361 8 w := by
  have htHi := htu.trans huHi
  have hsHi := hst.trans htHi
  have hrHi := hrs.trans hsHi
  have hThird := step_weight_le (stage_check_of_accepted third_checks hb (third_row_mem hr) hrHi) hqr
  have hFourth := step_weight_le (stage_check_of_accepted fourth_checks hb (fourth_row_mem hs) hsHi) hrs
  have hFifth := step_weight_le (stage_check_of_accepted fifth_checks hb (fifth_row_mem ht) htHi) hst
  have hSixth := step_weight_le (stage_check_of_accepted sixth_checks hb (sixth_row_mem hu) huHi) htu
  change padicValNat 2 (u + 1) + 0 ≤ suffixCap sixthCaps t at hSixth
  have hNodup : ([v,w,y] : List ℕ).Nodup := by
    simp [ne_of_lt hvw, ne_of_lt hwy, ne_of_lt (hvw.trans hwy)]
  have hLateCard : ([v,w,y] : List ℕ).toFinset.card = 3 :=
    List.toFinset_card_of_nodup hNodup
  have hLateMem (x : ℕ) (hx : x ∈ ([v,w,y] : List ℕ).toFinset) : x ∈ farNinePrimeList := by
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact hw
    · exact hy
  have hThree := late_three_weight_le hLateMem hLateCard
  rw [List.sum_toFinset _ hNodup] at hThree
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hThree
  have hTwo := late_two_weight_le hw hy hwy
  have hOne := late_one_weight_le hy
  simp only [farPrefixTailCap361]
  exact ⟨by omega, by omega, by omega, by omega, by omega, hTwo, hOne⟩

#print axioms far_prefix_tail_caps_361

end OMA.Erdos1052Z11FarPrefixRankData361
