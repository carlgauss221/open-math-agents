import Erdos1052Z11FarEightReducedHeads
import Erdos1052Z11TwelvePrefixTables
import Erdos1052Z11TwelvePrefixStages
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightPrefixSieve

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
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelveNinthCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11TwelveNinthCoreSieve (ninthCoreCandidates)
open OMA.Erdos1052Z11TwelveNinthSourceSieve (ninthSourcePairs)
open OMA.Erdos1052Z11TenPrefixProducts
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads twelve_prefix_head_mem)
open OMA.Erdos1052Z11TenPrefixTables
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed initial_recorded prior_cons)
open OMA.Erdos1052Z11FarEightPrefixTraversal
open OMA.Erdos1052Z11FarEightReducedHeads
open OMA.Erdos1052Z11TwelvePrefixStages
open OMA.Erdos1052Z11TwelvePrefixTables
open OMA.Erdos1052Z11TwelveRoundedBounds (initialRound initial_round_valid RoundValid advanceRound)
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

private theorem weaken_feasible {R : ℕ × ℕ} {x k l : ℕ} (hkl : k ≤ l)
    (h : tenPrefixFeasible R x k) : tenPrefixFeasible R x l := by
  unfold tenPrefixFeasible at h ⊢
  refine ⟨h.1, ?_⟩
  have hScale := Nat.mul_le_mul h.2 (Nat.pow_le_pow_left (Nat.le_succ x) (l - k))
  simpa only [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hkl] using hScale

/-- A traversal with the indicated feasibility cut supplies the rounded terminal condition. -/
theorem far_twelve_prefix_leaf_checked_with_cut {b p q r s t u v w y : ℕ}
    (cut : ℕ) (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (hSkip : ∀ {I : ℕ × ℕ} {lo hi x : ℕ}, 0 < x → lo ≤ x → x ≤ hi →
      skip I lo hi = true → leaf (advanceRound I x) x = true)
    (hHeads : ∀ i : Fin (twelvePrefixHeads b).length, farReducedHeadAt leaf skip cut b i.val = true)
    (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hwList : w ∈ twelveEighthCandidates b)
    (hyList : y ∈ twelveNinthCandidates b) (hsFloor : fifthCoreFloor b ≤ s)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v) (hvw : v < w) (hwy : w < y)
    (htHi : t < 134000000000000000000000) (huHi : u < 2340000000000000000000000)
    (hvHi : v < 134000000000000000000000000) (hyHi : y < 13400000000000000000000000000)
    (hDisjoint : ∀ c ∈ free b, ∀ a ∈ ({p,q,r,s,t,u,v,w,y} : Finset ℕ),
      ∀ d ∈ ({p,q,r,s,t,u,v,w,y} : Finset ℕ), c ∣ a + 1 → c ∣ d + 1 → a = d)
    (hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u} : Finset ℕ), (d,v) ∈ seventhSourcePairs b)
    (hwEligible : w ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u,v} : Finset ℕ), (d,w) ∈ eighthSourcePairs b)
    (hyEligible : y ∈ ninthCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u,v,w} : Finset ℕ), (d,y) ∈ ninthSourcePairs b)
    (hF1 : tenPrefixFeasible (prefixProducts b [p]) p (11 - cut))
    (hF2 : tenPrefixFeasible (prefixProducts b [p,q]) q (10 - cut))
    (hF3 : tenPrefixFeasible (prefixProducts b [p,q,r]) r (9 - cut))
    (hF4 : tenPrefixFeasible (prefixProducts b [p,q,r,s]) s (8 - cut))
    (hF5 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t]) t (7 - cut))
    (hF6 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u]) u (6 - cut))
    (hF7 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v]) v (5 - cut))
    (hF8 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v,w]) w (4 - cut))
    (hF9 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v,w,y]) y (3 - cut)) :
    ∃ I : ℕ × ℕ, RoundValid (prefixProducts b [p,q,r,s,t,u,v,w,y]) I ∧ leaf I y = true := by
  let S : Finset ℕ := {p,q,r,s,t,u,v,w,y}
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hwHi : w < 1000000000000000000000000000 := (Finset.mem_filter.mp hwList).2.2
  have hpq : p < q :=
    (show compatible b p q from (Finset.mem_filter.mp (Finset.mem_filter.mp hPair).1).2).1
  have hSub : ({p,q,r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact hx.elim Or.inl (fun h => h.elim (fun h' => Or.inr (Or.inl h'))
      (fun h' => Or.inr (Or.inr (Or.inl h'))))
  have hHead := twelve_prefix_head_mem hb hPair hrList hqr (hrs.trans hsHi)
    (fun c hc x hx y hy => hDisjoint c hc x (hSub hx) y (hSub hy)) (weaken_feasible (Nat.sub_le _ _) hF1) (weaken_feasible (Nat.sub_le _ _) hF2)
      (weaken_feasible (Nat.sub_le _ _) hF3)
  obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hHead
  have hStart := hHeads idx
  have hHeadFeasible : farHeadFeasibleUnder cut b (p,q,r) := ⟨hF1, hF2, hF3⟩
  rw [far_reduced_head_at_index, hIdx, farReducedHeadCheck, if_pos hHeadFeasible] at hStart
  change checkFarTwelveTail leaf skip (reducedFarStages cut b)
    (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p]) = true at hStart
  have hDen {R : ℕ × ℕ} (hR : R.1 < 2 * R.2) : 0 < R.2 :=
    Nat.pos_of_ne_zero (fun hz => Nat.not_lt_zero _ (by simpa only [hz, Nat.mul_zero] using hR))
  have hSorted (stage : Stage) (hMem : stage ∈ stages b) :
      (reduceFarStage cut stage).blocks.Pairwise (fun a b => a.lower ≤ b.lower) :=
    stage_blocks_sorted (stage := stage) hb hMem
  have hRound3 := initial_round_valid (hDen hF3.1)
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
  have hyMem : y ∈ S := by simp [S]
  obtain ⟨used4,hCheck4,hUsed4,hRound4⟩ := take_far_twelve_entry leaf skip hSkip (b := b) (S := S) (R := prefixProducts b [p,q,r]) (x := s)
    (prior := [r,q,p]) (last := r) (used := initialUsed b [r,q,p]) (stage := reduceFarStage cut (stageFour b))
    (later := [reduceFarStage cut (stageFive b),reduceFarStage cut (stageSix b),reduceFarStage cut (stageSeven b),reduceFarStage cut (stageEight b),reduceFarStage cut (stageNine b)]) hStart hRound3 (hDen hF3.1) (hSorted (stageFour b) (by simp [stages])) (four_sound b hb) (fourth_covered b hb s hsList hsFloor)
    hrs hsHi.le hF4 hPrev (initial_recorded b [r,q,p]) hsMem (Or.inl rfl) hDisjoint
  have hPrev4 := prior_cons hPrev hsMem hrs
  obtain ⟨used5,hCheck5,hUsed5,hRound5⟩ := take_far_twelve_entry leaf skip hSkip (b := b) (S := S) (R := prefixProducts b [p,q,r,s]) (x := t)
    (prior := [s,r,q,p]) (last := s) (used := used4) (stage := reduceFarStage cut (stageFive b))
    (later := [reduceFarStage cut (stageSix b),reduceFarStage cut (stageSeven b),reduceFarStage cut (stageEight b),reduceFarStage cut (stageNine b)]) hCheck4 hRound4 (hDen hF4.1) (hSorted (stageFive b) (by simp [stages])) (twelve_fifth_sound hb) (twelve_fifth_covered hb htList htHi)
    hst htHi.le hF5 hPrev4 hUsed4 htMem (Or.inl rfl) hDisjoint
  have hPrev5 := prior_cons hPrev4 htMem hst
  obtain ⟨used6,hCheck6,hUsed6,hRound6⟩ := take_far_twelve_entry leaf skip hSkip (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t]) (x := u)
    (prior := [t,s,r,q,p]) (last := t) (used := used5) (stage := reduceFarStage cut (stageSix b))
    (later := [reduceFarStage cut (stageSeven b),reduceFarStage cut (stageEight b),reduceFarStage cut (stageNine b)]) hCheck5 hRound5 (hDen hF5.1) (hSorted (stageSix b) (by simp [stages])) (twelve_sixth_sound hb) (twelve_sixth_covered hb huList huHi)
    htu huHi.le hF6 hPrev5 hUsed5 huMem (Or.inl rfl) hDisjoint
  have hPrev6 := prior_cons hPrev5 huMem htu
  obtain ⟨d7, hKey7, hSource7⟩ := twelve_seventh_covered hb hvList hvHi hvEligible
  have hSource7' : d7 = 0 ∨ d7 ∈ ([u,t,s,r,q,p] : List ℕ) := by
    apply hSource7.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨used7,hCheck7,hUsed7,hRound7⟩ := take_far_twelve_entry leaf skip hSkip (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u]) (x := v)
    (prior := [u,t,s,r,q,p]) (last := u) (used := used6) (stage := reduceFarStage cut (stageSeven b))
    (later := [reduceFarStage cut (stageEight b),reduceFarStage cut (stageNine b)]) hCheck6 hRound6 (hDen hF6.1) (hSorted (stageSeven b) (by simp [stages])) (twelve_seventh_sound hb) hKey7
    huv hvHi.le hF7 hPrev6 hUsed6 hvMem hSource7' hDisjoint
  have hPrev7 := prior_cons hPrev6 hvMem huv
  obtain ⟨d8, hKey8, hSource8⟩ := twelve_eighth_covered hb hwList hwEligible
  have hSource8' : d8 = 0 ∨ d8 ∈ ([v,u,t,s,r,q,p] : List ℕ) := by
    apply hSource8.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨used8,hCheck8,hUsed8,hRound8⟩ := take_far_twelve_entry leaf skip hSkip (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u,v]) (x := w)
    (prior := [v,u,t,s,r,q,p]) (last := v) (used := used7) (stage := reduceFarStage cut (stageEight b))
    (later := [reduceFarStage cut (stageNine b)]) hCheck7 hRound7 (hDen hF7.1) (hSorted (stageEight b) (by simp [stages])) (twelve_eighth_sound hb) hKey8
    hvw hwHi.le hF8 hPrev7 hUsed7 hwMem hSource8' hDisjoint
  have hPrev8 := prior_cons hPrev7 hwMem hvw
  obtain ⟨d9, hKey9, hSource9⟩ := twelve_ninth_covered hb hyList hyHi hyEligible
  have hSource9' : d9 = 0 ∨ d9 ∈ ([w,v,u,t,s,r,q,p] : List ℕ) := by
    apply hSource9.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨_,hCheck9,_,hRound9⟩ := take_far_twelve_entry leaf skip hSkip (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u,v,w]) (x := y)
    (prior := [w,v,u,t,s,r,q,p]) (last := w) (used := used8) (stage := reduceFarStage cut (stageNine b))
    (later := []) hCheck8 hRound8 (hDen hF8.1) (hSorted (stageNine b) (by simp [stages])) (twelve_ninth_sound hb) hKey9
    hwy hyHi.le hF9 hPrev8 hUsed8 hyMem hSource9' hDisjoint
  exact ⟨_, hRound9, hCheck9⟩

/-- The unreduced traversal is the case of a zero feasibility cut. -/
theorem far_twelve_prefix_leaf_checked {b p q r s t u v w y : ℕ}
    (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (hSkip : ∀ {I : ℕ × ℕ} {lo hi x : ℕ}, 0 < x → lo ≤ x → x ≤ hi →
      skip I lo hi = true → leaf (advanceRound I x) x = true)
    (hHeads : ∀ i : Fin (twelvePrefixHeads b).length, farHeadAt leaf skip b i.val = true)
    (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hwList : w ∈ twelveEighthCandidates b)
    (hyList : y ∈ twelveNinthCandidates b) (hsFloor : fifthCoreFloor b ≤ s)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v) (hvw : v < w) (hwy : w < y)
    (htHi : t < 134000000000000000000000) (huHi : u < 2340000000000000000000000)
    (hvHi : v < 134000000000000000000000000) (hyHi : y < 13400000000000000000000000000)
    (hDisjoint : ∀ c ∈ free b, ∀ a ∈ ({p,q,r,s,t,u,v,w,y} : Finset ℕ),
      ∀ d ∈ ({p,q,r,s,t,u,v,w,y} : Finset ℕ), c ∣ a + 1 → c ∣ d + 1 → a = d)
    (hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u} : Finset ℕ), (d,v) ∈ seventhSourcePairs b)
    (hwEligible : w ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u,v} : Finset ℕ), (d,w) ∈ eighthSourcePairs b)
    (hyEligible : y ∈ ninthCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u,v,w} : Finset ℕ), (d,y) ∈ ninthSourcePairs b)
    (hF1 : tenPrefixFeasible (prefixProducts b [p]) p 11)
    (hF2 : tenPrefixFeasible (prefixProducts b [p,q]) q 10)
    (hF3 : tenPrefixFeasible (prefixProducts b [p,q,r]) r 9)
    (hF4 : tenPrefixFeasible (prefixProducts b [p,q,r,s]) s 8)
    (hF5 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t]) t 7)
    (hF6 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u]) u 6)
    (hF7 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v]) v 5)
    (hF8 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v,w]) w 4)
    (hF9 : tenPrefixFeasible (prefixProducts b [p,q,r,s,t,u,v,w,y]) y 3) :
    ∃ I : ℕ × ℕ, RoundValid (prefixProducts b [p,q,r,s,t,u,v,w,y]) I ∧ leaf I y = true := by
  exact far_twelve_prefix_leaf_checked_with_cut 0 leaf skip hSkip
    (fun i => far_reduced_head_at_zero (hHeads i)) hb hPair hrList hsList htList huList hvList
    hwList hyList hsFloor hqr hrs hst htu huv hvw hwy htHi huHi hvHi hyHi hDisjoint
    hvEligible hwEligible hyEligible hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9

#print axioms far_twelve_prefix_leaf_checked_with_cut
#print axioms far_twelve_prefix_leaf_checked

end OMA.Erdos1052Z11FarEightPrefixSieve
