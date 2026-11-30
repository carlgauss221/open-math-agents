import Erdos1052Z11NearFifthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFiveCandidateSupport

open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightCoreList nearEightCoreCandidates nearEightSourceList nearEightSourcePairs)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open private sourceCandidateAt from Erdos1052Z11NearFifthSourceCandidates

/-- A common list containing the candidates for each of the first four
exterior primes after a close prime is inserted. -/
def nearFirstFourCandidateList (b c : ℕ) : List ℕ :=
  nearMinimumCandidateList b c ++
    (nearEightCoreList b c 3 ++ (nearEightSourceList b c 3).map Prod.snd) ++
    (nearEightCoreList b c 4 ++ (nearEightSourceList b c 4).map Prod.snd)

private theorem mem_core_or_source_list {b c x : ℕ} {rank : Fin 5}
    {keep : ℕ × ℕ → Prop} [DecidablePred keep]
    (hx : x ∈ nearEightCoreCandidates b c rank ∪
      ((nearEightSourcePairs b c rank).filter keep).image Prod.snd) :
    x ∈ nearEightCoreList b c rank ++ (nearEightSourceList b c rank).map Prod.snd := by
  apply List.mem_append.mpr
  rcases Finset.mem_union.mp hx with hCore | hSource
  · exact Or.inl (List.mem_toFinset.mp hCore)
  · obtain ⟨pair, hPair, hEq⟩ := Finset.mem_image.mp hSource
    exact Or.inr (List.mem_map.mpr ⟨pair, List.mem_toFinset.mp (Finset.mem_filter.mp hPair).1, hEq⟩)

/-- Each of the four ordered candidates belongs to the common list. -/
theorem near_first_four_candidate_mem {b c p q r s : ℕ}
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r) :
    p ∈ nearFirstFourCandidateList b c ∧ q ∈ nearFirstFourCandidateList b c ∧
      r ∈ nearFirstFourCandidateList b c ∧ s ∈ nearFirstFourCandidateList b c := by
  unfold nearSecondCandidates at hq
  unfold nearThirdCandidates at hr
  unfold nearFourthCandidates at hs
  have hqList := mem_core_or_source_list (b := b) (c := c) (rank := 3) (Finset.mem_filter.mp hq).1
  have hrList := mem_core_or_source_list (b := b) (c := c) (rank := 4) (Finset.mem_filter.mp hr).1
  have hsList := mem_core_or_source_list (b := b) (c := c) (rank := 4) (Finset.mem_filter.mp hs).1
  unfold nearFirstFourCandidateList
  exact ⟨List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hp)))),
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hqList))),
    List.mem_append.mpr (Or.inr hrList),
    List.mem_append.mpr (Or.inr hsList)⟩

private theorem fifth_source_shape {d t : ℕ} (ht : t ∈ nearFifthSourceCandidates d) :
    ∃ a j : ℕ, 1 ≤ a ∧ j ≤ 7 ∧ t + 1 = 2 ^ a * 11 ^ j * d := by
  unfold nearFifthSourceCandidates at ht
  obtain ⟨i, _, hRow⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ht)
  obtain ⟨j, hj, hAt⟩ := List.mem_filterMap.mp hRow
  have hjLt := List.mem_range.mp hj
  simp only [sourceCandidateAt] at hAt
  split at hAt
  · rename_i hScreen
    have hEq := Option.some.inj hAt
    have hPositive : 1 ≤ 2 ^ (i + 1) * 11 ^ j * d := by
      have hFloor := hScreen.1
      omega
    refine ⟨i + 1, j, by omega, by omega, ?_⟩
    rw [← hEq, Nat.sub_add_cancel hPositive]
  · contradiction

/-- The fifth candidate comes from one of the two core lists or is supplied
by one of the earlier four exterior primes. -/
theorem near_fifth_candidate_core_or_source {b c p q r s t : ℕ}
    (ht : t ∈ nearFifthCandidates b c p q r s) :
    t ∈ nearEightCoreList b c 4 ∨ t ∈ nearFifthHighCoreList b c ∨
      ∃ d ∈ ([p, q, r, s] : List ℕ), ∃ a j : ℕ, 1 ≤ a ∧ j ≤ 7 ∧ t + 1 = 2 ^ a * 11 ^ j * d := by
  unfold nearFifthCandidates at ht
  rcases Finset.mem_union.mp (Finset.mem_filter.mp ht).1 with hCore | hSource
  · rcases Finset.mem_union.mp hCore with hLow | hHigh
    · exact Or.inl (List.mem_toFinset.mp hLow)
    · exact Or.inr (Or.inl (List.mem_toFinset.mp hHigh))
  · obtain ⟨d, hd, hAt⟩ := Finset.mem_biUnion.mp hSource
    have hdList : d ∈ ([p, q, r, s] : List ℕ) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
        using hd
    exact Or.inr (Or.inr ⟨d, hdList, fifth_source_shape hAt⟩)

#print axioms near_first_four_candidate_mem
#print axioms near_fifth_candidate_core_or_source

end OMA.Erdos1052Z11NearFiveCandidateSupport
