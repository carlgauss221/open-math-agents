import Erdos1052Z11NearSevenBinaryIndexCatalogs
import Erdos1052Z11NearMinimumSupport

namespace OMA.Erdos1052Z11NearSeventhSourceOrder

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs (nearSingleSophieSevenBinaryIndexList)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 6500

private def successorCandidate (M j : ℕ) : ℕ := 2 * 11 ^ j * M - 1

private def mixedFactors : List ℕ :=
  [907039141, 2147477503, 2147483647, 2618044087, 3429742051]

private theorem mixed_factor_in_list {b c f : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hf : f ∈ availableFactors b c) (hfHi : f ≤ 3429742051) : f ∈ mixedFactors :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ f ∈ availableFactors b c, f ≤ 3429742051 → f ∈ mixedFactors) b hb c hc f hf hfHi

private def orderCell (v k : ℕ) : Bool :=
  if (v - 1) % (4 * k) = 0 then decide ((2 ^ (2 * k) + 1) % v ≠ 0) else true

private def sourceCandidateCheck (v : ℕ) : Bool :=
  if 58922351164924629223 ≤ v ∧ v < 1191 * 10 ^ 27 then
    nearSingleSophieSevenBinaryIndexList.all (orderCell v)
  else true

def seventhSourceListCheck (ds : List ℕ) : Bool :=
  ds.all fun d =>
    ((List.range 10).all fun j => sourceCandidateCheck (successorCandidate d j)) &&
      mixedFactors.all fun f =>
        (List.range 2).all fun j => sourceCandidateCheck (successorCandidate (d * f) j)

private theorem seventh_not_dvd_of_candidate_check {v k : ℕ}
    (hCheck : sourceCandidateCheck v = true)
    (hk : k ∈ nearSingleSophieSevenBinaryIndexList)
    (hvLo : 58922351164924629223 ≤ v) (hvHi : v < 1191 * 10 ^ 27)
    (hOrder : (4 * k) ∣ v - 1) : ¬ v ∣ 2 ^ (2 * k) + 1 := by
  unfold sourceCandidateCheck at hCheck
  rw [if_pos ⟨hvLo, hvHi⟩] at hCheck
  have hCell := List.all_eq_true.mp hCheck k hk
  unfold orderCell at hCell
  rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hOrder)] at hCell
  intro hDvd
  exact (of_decide_eq_true hCell) (Nat.dvd_iff_mod_eq_zero.mp hDvd)

theorem source_not_dvd_of_check {ds : List ℕ} {k d j : ℕ}
    (hCheck : seventhSourceListCheck ds = true)
    (hk : k ∈ nearSingleSophieSevenBinaryIndexList) (hd : d ∈ ds) (hj : j ≤ 9)
    (hvLo : 58922351164924629223 ≤ 2 * 11 ^ j * d - 1)
    (hvHi : 2 * 11 ^ j * d - 1 < 1191 * 10 ^ 27)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * d - 1) - 1) :
    ¬ (2 * 11 ^ j * d - 1) ∣ 2 ^ (2 * k) + 1 := by
  have hRow := List.all_eq_true.mp hCheck d hd
  have hSimple := (Bool.and_eq_true_iff.mp hRow).1
  have hCandidate := List.all_eq_true.mp hSimple j (List.mem_range.mpr (by omega))
  exact seventh_not_dvd_of_candidate_check hCandidate hk hvLo hvHi hOrder

theorem mixed_not_dvd_of_check {ds : List ℕ} {b c k d f j : ℕ}
    (hCheck : seventhSourceListCheck ds = true)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hk : k ∈ nearSingleSophieSevenBinaryIndexList) (hd : d ∈ ds)
    (hf : f ∈ availableFactors b c) (hfHi : f ≤ 3429742051) (hj : j ≤ 1)
    (hvLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hvHi : 2 * 11 ^ j * (d * f) - 1 < 1191 * 10 ^ 27)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ 2 ^ (2 * k) + 1 := by
  have hRow := List.all_eq_true.mp hCheck d hd
  have hMixed := (Bool.and_eq_true_iff.mp hRow).2
  have hfList := mixed_factor_in_list hb hc hf hfHi
  have hFactor := List.all_eq_true.mp hMixed f hfList
  have hCandidate := List.all_eq_true.mp hFactor j (List.mem_range.mpr (by omega))
  exact seventh_not_dvd_of_candidate_check hCandidate hk hvLo hvHi hOrder

theorem seventh_source_check_take_drop {ds : List ℕ} {n : ℕ}
    (hHead : seventhSourceListCheck (ds.take n) = true)
    (hTail : seventhSourceListCheck (ds.drop n) = true) :
    seventhSourceListCheck ds = true := by
  have hAppend : seventhSourceListCheck (ds.take n ++ ds.drop n) = true := by
    unfold seventhSourceListCheck at hHead hTail ⊢
    simp only [List.all_append, hHead, hTail, Bool.true_and]
  simpa only [List.take_append_drop] using hAppend

#print axioms source_not_dvd_of_check
#print axioms mixed_not_dvd_of_check

end OMA.Erdos1052Z11NearSeventhSourceOrder
