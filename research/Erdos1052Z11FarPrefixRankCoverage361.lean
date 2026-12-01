import Erdos1052Z11FarPrefixRankData361
import Erdos1052Z11SeventhExteriorCandidateCases
import Erdos1052Z11FarNineCatalogData
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11FarPrefixRankData361

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farEighthPrimeList)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

open private firstRows thirdRows fourthRows fifthRows sixthRows
  first_row_mem third_row_mem fourth_row_mem fifth_row_mem sixth_row_mem
  from Erdos1052Z11FarFirstSixWeightBounds

section Seventh
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreCandidates seventhCoreFloor)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open private candidateTable excludedMultipliers from Erdos1052Z11SeventhCoreSieve
open private pairTable excludedSources from Erdos1052Z11SeventhSourceSieve

private def seventhRows (b : ℕ) : List ℕ :=
  ((candidateTable.filter (fun row =>
    decide (seventhCoreFloor b < row.1 ∧ row.2 ∉ excludedMultipliers b))).map Prod.fst) ++
  ((pairTable.filter fun pair => decide (pair.1 ∉ excludedSources b)).map Prod.snd)

private theorem seventh_row_mem {b x : ℕ} (hx : x ∈ seventhCandidates b) :
    x ∈ seventhRows b := by
  rcases Finset.mem_union.mp hx with hCore | hSource
  · exact List.mem_append_left _ (List.mem_toFinset.mp hCore)
  · obtain ⟨pair, hPair, rfl⟩ := Finset.mem_image.mp hSource
    obtain ⟨hRow, hAllowed⟩ := Finset.mem_filter.mp hPair
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨pair, List.mem_filter.mpr ⟨List.mem_toFinset.mp hRow, decide_eq_true hAllowed⟩, rfl⟩)
end Seventh

private def unsortedKeys (b : ℕ) : ℕ → List ℕ
  | 1 => firstRows b
  | 2 => (thirdRows b).filter fun p => decide (p < 900000000000000000000)
  | 3 => thirdRows b
  | 4 => fourthRows b
  | 5 => (fifthRows b).filter fun p => decide (p < 10 ^ 26)
  | 6 => (sixthRows b).filter fun p => decide (p < 10 ^ 26)
  | 7 => (seventhRows b).filter fun p => decide (p < 12 * 10 ^ 26)
  | 8 => farEighthPrimeList.filter fun p => decide (p < 11 * 10 ^ 27)
  | _ => []

private def ascendingCheck : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && ascendingCheck (b :: rest)

private theorem ascending_of_check {xs : List ℕ} (h : ascendingCheck xs = true) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    cases xs with
    | nil => exact List.pairwise_singleton (· ≤ ·) a
    | cons b rest =>
      obtain ⟨hab, hRest⟩ := Bool.and_eq_true_iff.mp h
      have hSorted := ih hRest
      refine List.pairwise_cons.mpr ⟨?_, hSorted⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact of_decide_eq_true hab
      · have hAB : a ≤ b := of_decide_eq_true hab
        exact hAB.trans ((List.pairwise_cons.mp hSorted).1 x hx)

private def weightCheck (a : ℕ × ℕ) : Bool :=
  decide ((2 : ℕ) ^ a.2 ∣ a.1 + 1 ∧ ¬ (2 : ℕ) ^ (a.2 + 1) ∣ a.1 + 1)

private def keyCheck (k : ℕ) (source keys : List ℕ) : Bool :=
  if k = 8 then decide (keys = source) else source.all keys.contains

private def rankCheck (b k : ℕ) : Bool :=
  let weighted := farPrefixRows361 b k
  let keys := weighted.map Prod.fst
  keyCheck k (unsortedKeys b k) keys && (weighted.all weightCheck && ascendingCheck keys)

private def earlyRanks : List ℕ := [1,2,3,4,5,6,7]

private theorem ranks_first_checked : earlyRanks.all (rankCheck 57541523965341613) = true := by
  decide +kernel

private theorem ranks_second_checked : earlyRanks.all (rankCheck 57541523968855453) = true := by
  decide +kernel

private theorem eighth_rank_checked : rankCheck 57541523965341613 8 = true := by
  decide +kernel

private theorem rank_check_of_bounds {b k : ℕ} (hb : b ∈ partners) (hkLo : 1 ≤ k)
    (hkHi : k ≤ 8) : rankCheck b k = true := by
  by_cases hEight : k = 8
  · subst k
    have hRows : farPrefixRows361 b 8 = farPrefixRows361 57541523965341613 8 := rfl
    have hKeys : unsortedKeys b 8 = unsortedKeys 57541523965341613 8 := rfl
    simpa only [rankCheck, hRows, hKeys] using eighth_rank_checked
  have hk : k ∈ earlyRanks := by
    have hkUpper : k ≤ 7 := by omega
    interval_cases k <;> decide
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact List.all_eq_true.mp ranks_first_checked k hk
  · exact List.all_eq_true.mp ranks_second_checked k hk

private theorem key_mem_of_check {k x : ℕ} {source keys : List ℕ}
    (h : keyCheck k source keys = true) (hx : x ∈ source) : x ∈ keys := by
  by_cases hEight : k = 8
  · have hEq : keys = source := of_decide_eq_true (by simpa only [keyCheck, if_pos hEight] using h)
    exact hEq.symm ▸ hx
  · have hAll : source.all keys.contains = true := by simpa only [keyCheck, if_neg hEight] using h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll x hx)

private theorem row_weight_eq {x a : ℕ} (h : weightCheck (x, a) = true) :
    a = padicValNat 2 (x + 1) := by
  change decide ((2 : ℕ) ^ a ∣ x + 1 ∧ ¬ (2 : ℕ) ^ (a + 1) ∣ x + 1) = true at h
  obtain ⟨hDvd, hNoDvd⟩ := of_decide_eq_true h
  have hIff {j : ℕ} :
      (2 : ℕ) ^ j ∣ x + 1 ↔ j ≤ padicValNat 2 (x + 1) :=
    padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero x)
  have hLo := hIff.mp hDvd
  have hHi : ¬ a + 1 ≤ padicValNat 2 (x + 1) := fun hLe => hNoDvd (hIff.mpr hLe)
  omega

private theorem weighted_row_of_key {b k x : ℕ} (hb : b ∈ partners) (hkLo : 1 ≤ k) (hkHi : k ≤ 8)
    (hx : x ∈ unsortedKeys b k) : (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b k := by
  obtain ⟨hKeys, hWeightsAndOrder⟩ := Bool.and_eq_true_iff.mp (rank_check_of_bounds hb hkLo hkHi)
  have hWeights := (Bool.and_eq_true_iff.mp hWeightsAndOrder).1
  have hxMap : x ∈ (farPrefixRows361 b k).map Prod.fst := key_mem_of_check hKeys hx
  obtain ⟨⟨y,a⟩, ha, hy⟩ := List.mem_map.mp hxMap
  change y = x at hy
  subst y
  have haEq := row_weight_eq (List.all_eq_true.mp hWeights (x,a) ha)
  exact haEq ▸ ha

theorem far_prefix_row_one_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ farFirsts b) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 1 :=
  weighted_row_of_key hb (by decide) (by decide) (first_row_mem hx)

theorem far_prefix_row_two_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ secondCandidates b)
    (hHi : x < 900000000000000000000) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 2 :=
  weighted_row_of_key hb (by decide) (by decide) (List.mem_filter.mpr ⟨third_row_mem hx, decide_eq_true hHi⟩)

theorem far_prefix_row_three_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ secondCandidates b) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 3 :=
  weighted_row_of_key hb (by decide) (by decide) (third_row_mem hx)

theorem far_prefix_row_four_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ shortFourthCandidates b) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 4 :=
  weighted_row_of_key hb (by decide) (by decide) (fourth_row_mem hx)

theorem far_prefix_row_five_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ fifthCandidates b)
    (hHi : x < 10 ^ 26) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 5 :=
  weighted_row_of_key hb (by decide) (by decide) (List.mem_filter.mpr ⟨fifth_row_mem hx, decide_eq_true hHi⟩)

theorem far_prefix_row_six_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ sixthCandidates b)
    (hHi : x < 10 ^ 26) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 6 :=
  weighted_row_of_key hb (by decide) (by decide) (List.mem_filter.mpr ⟨sixth_row_mem hx, decide_eq_true hHi⟩)

theorem far_prefix_row_seven_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ seventhCandidates b)
    (hHi : x < 12 * 10 ^ 26) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 7 :=
  weighted_row_of_key hb (by decide) (by decide) (List.mem_filter.mpr ⟨seventh_row_mem hx, decide_eq_true hHi⟩)

theorem far_prefix_row_eight_mem_361 {b x : ℕ} (hb : b ∈ partners) (hx : x ∈ farEighthPrimeList)
    (hHi : x < 11 * 10 ^ 27) :
    (x, padicValNat 2 (x + 1)) ∈ farPrefixRows361 b 8 :=
  weighted_row_of_key hb (by decide) (by decide) (List.mem_filter.mpr ⟨hx, decide_eq_true hHi⟩)

theorem far_prefix_rows_sorted_361 {b k : ℕ} (hb : b ∈ partners) (hkLo : 1 ≤ k)
    (hkHi : k ≤ 8) : (farPrefixRows361 b k).Pairwise (fun a b => a.1 ≤ b.1) := by
  apply List.pairwise_map.mp
  have hWeightsAndOrder := (Bool.and_eq_true_iff.mp (rank_check_of_bounds hb hkLo hkHi)).2
  exact ascending_of_check (Bool.and_eq_true_iff.mp hWeightsAndOrder).2

#print axioms far_prefix_row_one_mem_361
#print axioms far_prefix_row_two_mem_361
#print axioms far_prefix_row_three_mem_361
#print axioms far_prefix_row_four_mem_361
#print axioms far_prefix_row_five_mem_361
#print axioms far_prefix_row_six_mem_361
#print axioms far_prefix_row_seven_mem_361
#print axioms far_prefix_row_eight_mem_361
#print axioms far_prefix_rows_sorted_361

end OMA.Erdos1052Z11FarPrefixRankData361
