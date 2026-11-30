import Erdos1052Z11TenPrefixHeads
import Erdos1052Z11TenPrefixRows
import Erdos1052Z11TenPrefixTraversal
import Erdos1052Z11TenPrefixTables
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11TenEighthCandidates (tenEighthCandidates)
open OMA.Erdos1052Z11TenPrefixProducts
open OMA.Erdos1052Z11TenPrefixHeads (ten_prefix_head_mem)
open OMA.Erdos1052Z11TenPrefixRows (checked_head)
open OMA.Erdos1052Z11TenPrefixTables
open OMA.Erdos1052Z11TenPrefixTraversal
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

/-- Every feasible eight-prime prefix in either far profile satisfies
the two integer comparisons that bound its next prime. -/
theorem ten_prefix_checks {b p q r s t u v w : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hwList : w ∈ tenEighthCandidates b)
    (hsFloor : fifthCoreFloor b ≤ s)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v) (hvw : v < w)
    (htHi : t < 100000000000000000000000) (huHi : u < 1700000000000000000000000)
    (hvHi : v < 90000000000000000000000000)
    (hDisjoint : ∀ c ∈ free b, ∀ x ∈ ({p,q,r,s,t,u,v,w} : Finset ℕ),
      ∀ y ∈ ({p,q,r,s,t,u,v,w} : Finset ℕ), c ∣ x + 1 → c ∣ y + 1 → x = y)
    (hEligible : w ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u,v} : Finset ℕ), (d,w) ∈ eighthSourcePairs b)
    (hF1 : tenPrefixFeasible (prefixProducts b [p]) p 9)
    (hF2 : tenPrefixFeasible (prefixProducts b [p,q]) q 8)
    (hF3 : tenPrefixFeasible (prefixProducts b [p,q,r]) r 7)
    (hF4 : tenPrefixFeasible (prefixProducts b [p,q,r,s]) s 6)
    (hF5 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t]) t 5)
    (hF6 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u]) u 4)
    (hF7 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v]) v 3)
    (hF8 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v,w]) w 2) :
    tenPrefixChecks (prefixProducts b [p,q,r,s,t,u,v,w]) := by
  let S : Finset ℕ := {p,q,r,s,t,u,v,w}
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hwHi : w < 600000000000000000000000000 := (Finset.mem_filter.mp hwList).2.2
  have hpq : p < q :=
    (show compatible b p q from (Finset.mem_filter.mp (Finset.mem_filter.mp hPair).1).2).1
  have hSub : ({p,q,r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact hx.elim Or.inl (fun h => h.elim (fun h' => Or.inr (Or.inl h'))
      (fun h' => Or.inr (Or.inr (Or.inl h'))))
  have hHead := ten_prefix_head_mem hb hPair hrList hqr (hrs.trans hsHi)
    (fun c hc x hx y hy => hDisjoint c hc x (hSub hx) y (hSub hy)) hF1 hF2 hF3
  obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hHead
  have hStart := checked_head hb idx
  rw [hIdx] at hStart
  change checkTail [stageFour b,stageFive b,stageSix b,stageSeven b,stageEight b]
    (prefixProducts b [p,q,r]) r [r,q,p] (initialUsed b [r,q,p]) = true at hStart
  have hPrev : ∀ x ∈ ([r,q,p] : List ℕ), x ∈ S ∧ x ≤ r := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by simp [S], le_rfl⟩
    · exact ⟨by simp [S], hqr.le⟩
    · exact ⟨by simp [S], (hpq.trans hqr).le⟩
  have hsMem : s ∈ S := by simp [S]
  have htMem : t ∈ S := by simp [S]
  have huMem : u ∈ S := by simp [S]
  have hvMem : v ∈ S := by simp [S]
  have hwMem : w ∈ S := by simp [S]
  obtain ⟨used4,hCheck4,hUsed4⟩ := take_entry (b := b) (S := S) (R := prefixProducts b [p,q,r]) (x := s)
    (prior := [r,q,p]) (last := r) (used := initialUsed b [r,q,p]) (stage := stageFour b)
    (later := [stageFive b,stageSix b,stageSeven b,stageEight b]) hStart (four_sound b hb)
    (fourth_covered b hb s hsList hsFloor) hF3.1 hrs hsHi.le hF4 hPrev
    (initial_recorded b [r,q,p]) hsMem (Or.inl rfl) hDisjoint
  have hPrev4 := prior_cons hPrev hsMem hrs
  obtain ⟨used5,hCheck5,hUsed5⟩ := take_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s]) (x := t)
    (prior := [s,r,q,p]) (last := s) (used := used4) (stage := stageFive b)
    (later := [stageSix b,stageSeven b,stageEight b]) hCheck4 (five_sound b hb)
    (fifth_covered b hb t htList htHi) hF4.1 hst htHi.le hF5 hPrev4
    hUsed4 htMem (Or.inl rfl) hDisjoint
  have hPrev5 := prior_cons hPrev4 htMem hst
  obtain ⟨used6,hCheck6,hUsed6⟩ := take_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t]) (x := u)
    (prior := [t,s,r,q,p]) (last := t) (used := used5) (stage := stageSix b)
    (later := [stageSeven b,stageEight b]) hCheck5 (six_sound b hb)
    (sixth_covered b hb u huList huHi) hF5.1 htu huHi.le hF6 hPrev5
    hUsed5 huMem (Or.inl rfl) hDisjoint
  have hPrev6 := prior_cons hPrev5 huMem htu
  obtain ⟨used7,hCheck7,hUsed7⟩ := take_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u]) (x := v)
    (prior := [u,t,s,r,q,p]) (last := u) (used := used6) (stage := stageSeven b)
    (later := [stageEight b]) hCheck6 (seven_sound b hb)
    (seventh_covered b hb v hvList hvHi) hF6.1 huv hvHi.le hF7 hPrev6
    hUsed6 hvMem (Or.inl rfl) hDisjoint
  have hPrev7 := prior_cons hPrev6 hvMem huv
  obtain ⟨d, hKey, hSource⟩ := eighth_covered hb hwList hEligible
  have hSource' : d = 0 ∨ d ∈ ([v,u,t,s,r,q,p] : List ℕ) := by
    apply hSource.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨_,hCheck8,_⟩ := take_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u,v]) (x := w)
    (prior := [v,u,t,s,r,q,p]) (last := v) (used := used7) (stage := stageEight b)
    (later := []) hCheck7 (eight_sound b hb) hKey
    hF7.1 hvw hwHi.le hF8 hPrev7 hUsed7 hwMem hSource' hDisjoint
  exact of_decide_eq_true hCheck8

end OMA.Erdos1052Z11TenPrefixSieve
