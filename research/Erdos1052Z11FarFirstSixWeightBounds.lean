import Erdos1052Z11FarNineSmallPrefixWeightChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFirstSixWeightBounds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open private weight_le_of_no_dvd pair_weight_le_of_no_dvd from Erdos1052Z11FarNineSmallPrefixWeightChecks

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- A row contributes its weight cap whenever its cutoff is above the given prime. -/
private def suffixCap : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (cutoff, weight) :: rows, p =>
      max (if p < cutoff then weight else 0) (suffixCap rows p)

private theorem suffix_cap_antitone (rows : List (ℕ × ℕ)) : Antitone (suffixCap rows) := by
  intro x y hxy
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
      obtain ⟨cutoff, weight⟩ := row
      apply max_le_max _ ih
      by_cases hy : y < cutoff
      · simp [hy, lt_of_le_of_lt hxy hy]
      · simp [hy]

private def sixthCaps : List (ℕ × ℕ) := [
  (98523384875472072704605603, 2), (95067730554074187268772863, 10),
  (87823276023035245826490367, 14), (84954017586173066574036991, 20),
  (73139802792869920004636671, 21), (50283614423194285887193087, 44),
  (20077023960127395231432703, 46), (1571367447174874444857343, 70)]

private def fifthCaps : List (ℕ × ℕ) := [
  (1186191341455798014309631, 78), (1176923801435214492729343, 91),
  (785683723539058710806527, 112), (415567061348713106505727, 114),
  (383634630657928331263, 128)]

private def fourthCaps : List (ℕ × ℕ) := [
  (4633559988187553595391, 134), (2721148123422585257983, 147),
  (648147725985517666303, 152), (383634630657928331263, 172)]

private def thirdCaps : List (ℕ × ℕ) := [
  (6586324892829310687651, 2), (6493253910922105192447, 38),
  (4380161736887551497871, 138), (3011361496229313396223, 143),
  (2721148123422585257983, 167), (1684930904856882839551, 176),
  (648147725985517666303, 185), (383634630657928331263, 210),
  (117845041088275939327, 211)]

private def StepCheck (before after : List (ℕ × ℕ)) (p : ℕ) : Prop :=
  let afterCap := suffixCap after p
  let beforeCap := suffixCap before (p - 1)
  afterCap ≤ beforeCap ∧ ¬ (2 : ℕ) ^ (beforeCap - afterCap + 1) ∣ p + 1

private instance (before after : List (ℕ × ℕ)) (p : ℕ) : Decidable (StepCheck before after p) := by
  unfold StepCheck
  infer_instance

private theorem step_weight_le {before after : List (ℕ × ℕ)} {x p : ℕ}
    (hChecked : StepCheck before after p) (hOrder : x < p) :
    padicValNat 2 (p + 1) + suffixCap after p ≤ suffixCap before x := by
  have hWeight := weight_le_of_no_dvd hChecked.2
  have hRemaining := hChecked.1
  calc
    _ ≤ suffixCap before (p - 1) := by omega
    _ ≤ suffixCap before x := suffix_cap_antitone before (by omega)

-- Check source lists directly, using membership in the exported finite sets for coverage.
section
open private candidateList from Erdos1052Z11Core45FarSieveTable

private def firstRows (b : ℕ) : List ℕ :=
  (candidateList b).filter fun p => decide (p < 600000000000000000000)

private theorem first_row_mem {b p : ℕ} (hp : p ∈ farFirsts b) : p ∈ firstRows b := by
  obtain ⟨hCandidate, hHi⟩ := Finset.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨List.mem_toFinset.mp hCandidate, decide_eq_true hHi⟩
end

section
open private candidateList from Erdos1052Z11SecondCoreSieve

private def thirdRows (b : ℕ) : List ℕ := candidateList b
private def fourthRows (b : ℕ) : List ℕ :=
  (thirdRows b).filter fun p => decide (70243201813508792023 < p ∧ p < 4700000000000000000000)

private theorem third_row_mem {b p : ℕ} (hp : p ∈ secondCandidates b) : p ∈ thirdRows b :=
  List.mem_toFinset.mp hp

private theorem fourth_row_mem {b p : ℕ} (hp : p ∈ shortFourthCandidates b) :
    p ∈ fourthRows b := by
  obtain ⟨hCandidate, hBounds⟩ := Finset.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨third_row_mem hCandidate, decide_eq_true hBounds⟩
end

section
open private candidateList from Erdos1052Z11FifthCoreSieve
open private pairList from Erdos1052Z11FifthSourceSieve

private def fifthRows (b : ℕ) : List ℕ := candidateList b ++ (pairList b).map Prod.snd

private theorem fifth_row_mem {b p : ℕ} (hp : p ∈ fifthCandidates b) : p ∈ fifthRows b := by
  rcases Finset.mem_union.mp hp with hCore | hSource
  · exact List.mem_append_left _ (List.mem_toFinset.mp hCore)
  · obtain ⟨pq, hpq, hEq⟩ := Finset.mem_image.mp hSource
    exact List.mem_append_right _ (List.mem_map.mpr ⟨pq, List.mem_toFinset.mp hpq, hEq⟩)
end

section
open private candidateList from Erdos1052Z11SixthCoreSieve
open private pairList from Erdos1052Z11SixthSourceSieve

private def sixthRows (b : ℕ) : List ℕ := candidateList b ++ (pairList b).map Prod.snd

private theorem sixth_row_mem {b p : ℕ} (hp : p ∈ sixthCandidates b) : p ∈ sixthRows b := by
  rcases Finset.mem_union.mp hp with hCore | hSource
  · exact List.mem_append_left _ (List.mem_toFinset.mp hCore)
  · obtain ⟨pq, hpq, hEq⟩ := Finset.mem_image.mp hSource
    exact List.mem_append_right _ (List.mem_map.mpr ⟨pq, List.mem_toFinset.mp hpq, hEq⟩)
end

private def partnerRows : List ℕ := [57541523965341613, 57541523968855453]

private theorem partner_row_mem {b : ℕ} (hb : b ∈ partners) : b ∈ partnerRows := by
  simpa [partners, partnerRows] using hb

private def stageAccepted (rows : ℕ → List ℕ) (before after : List (ℕ × ℕ)) : Bool :=
  partnerRows.all fun b =>
    (rows b).all fun p => decide (p < 10 ^ 26 → StepCheck before after p)

private theorem stage_check_of_accepted {rows : ℕ → List ℕ}
    {before after : List (ℕ × ℕ)} (h : stageAccepted rows before after = true)
    {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ rows b) (hHi : p < 10 ^ 26) :
    StepCheck before after p := by
  have hProfile := List.all_eq_true.mp h b (partner_row_mem hb)
  exact of_decide_eq_true (List.all_eq_true.mp hProfile p hp) hHi

private theorem sixth_checks : stageAccepted sixthRows sixthCaps [] = true := by
  decide +kernel

private theorem fifth_checks : stageAccepted fifthRows fifthCaps sixthCaps = true := by
  decide +kernel

private theorem fourth_checks : stageAccepted fourthRows fourthCaps fifthCaps = true := by
  decide +kernel

private theorem third_checks : stageAccepted thirdRows thirdCaps fourthCaps = true := by
  decide +kernel

private def PairCheck (p q : ℕ) : Prop :=
  suffixCap thirdCaps q ≤ 282 ∧ ¬ (2 : ℕ) ^ (282 - suffixCap thirdCaps q + 1) ∣
    (p + 1) * (q + 1)

private instance (p q : ℕ) : Decidable (PairCheck p q) := by
  unfold PairCheck
  infer_instance

private theorem pair_checks :
    (partnerRows.all fun b => (firstRows b).all fun p =>
      (thirdRows b).all fun q => decide (p < q → q < 900000000000000000000 → PairCheck p q)) =
      true := by
  decide +kernel

/-- The first six ordered exterior primes contribute at most 282 to the binary valuation. -/
theorem far_first_six_weight_le_282 {b p q r s t u : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hr : r ∈ secondCandidates b)
    (hs : s ∈ shortFourthCandidates b) (ht : t ∈ fifthCandidates b) (hu : u ∈ sixthCandidates b)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (huHi : u < 10 ^ 26) :
    padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
      padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) ≤ 282 := by
  obtain ⟨hIndependent, hpBound, hqBound⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFar : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hp, hpBound⟩
  have hProfile := List.all_eq_true.mp pair_checks b (partner_row_mem hb)
  have hFirst := List.all_eq_true.mp hProfile p (first_row_mem hpFar)
  have hAccepted : PairCheck p q :=
    of_decide_eq_true (List.all_eq_true.mp hFirst q (third_row_mem hq)) hpq hqBound
  obtain ⟨hThirdCap, hPairCheck⟩ := hAccepted
  have hPairWeight := pair_weight_le_of_no_dvd hPairCheck
  have htHi := htu.trans huHi
  have hsHi := hst.trans htHi
  have hrHi := hrs.trans hsHi
  have hThird := step_weight_le (stage_check_of_accepted third_checks hb (third_row_mem hr) hrHi) hqr
  have hFourth := step_weight_le (stage_check_of_accepted fourth_checks hb (fourth_row_mem hs) hsHi) hrs
  have hFifth := step_weight_le (stage_check_of_accepted fifth_checks hb (fifth_row_mem ht) htHi) hst
  have hSixth := step_weight_le (stage_check_of_accepted sixth_checks hb (sixth_row_mem hu) huHi) htu
  change padicValNat 2 (u + 1) + 0 ≤ suffixCap sixthCaps t at hSixth
  omega

#print axioms far_first_six_weight_le_282

end OMA.Erdos1052Z11FarFirstSixWeightBounds
