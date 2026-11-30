import Erdos1052Z11TenPrefixHeads
import Erdos1052Z11EightGapRows
import Erdos1052Z11EightGapTraversal
import Erdos1052Z11TenPrefixTables
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightPrefixGapSieve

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
open OMA.Erdos1052Z11EightGapRows (checked_gap_head)
open OMA.Erdos1052Z11TenPrefixTables
open OMA.Erdos1052Z11TenPrefixTraversal (initialUsed initial_recorded prior_cons)
open OMA.Erdos1052Z11EightGapArithmetic
open OMA.Erdos1052Z11EightGapTraversal
open OMA.Erdos1052Z11EightGapUVTables
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private W from Erdos1052Z11Without240283
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

/-- A compact eight-prime prefix below two has a seeded abundance
at most two minus the stated gap. -/
theorem eight_prefix_gap {b p q r s t u v w : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hwList : w ∈ tenEighthCandidates b)
    (hsFloor : fifthCoreFloor b ≤ s)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v) (hvw : v < w)
    (htHi : t < 67000000000000000000000) (huHi : u < 1100000000000000000000000)
    (hvHi : v < 45000000000000000000000000) (hwHi : w < 220000000000000000000000000)
    (hDisjoint : ∀ c ∈ free b, ∀ x ∈ ({p,q,r,s,t,u,v,w} : Finset ℕ),
      ∀ y ∈ ({p,q,r,s,t,u,v,w} : Finset ℕ), c ∣ x + 1 → c ∣ y + 1 → x = y)
    (huEligible : u ∈ sixthCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t} : Finset ℕ), (d,u) ∈ sixthSourcePairs b)
    (hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u} : Finset ℕ), (d,v) ∈ seventhSourcePairs b)
    (hwEligible : w ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p,q,r,s,t,u,v} : Finset ℕ), (d,w) ∈ eighthSourcePairs b)
    (hRaw8 : gapRatio (prefixProducts b [p,q,r,s,t,u,v,w]) < 2) :
    seedRatio 382 78 * gapRatio (prefixProducts b [p,q,r,s,t,u,v,w]) ≤ 2 - 6 / (10 : ℚ) ^ 28 := by
  let S : Finset ℕ := {p,q,r,s,t,u,v,w}
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  obtain ⟨hInnerPair, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hPairs, hCompat⟩ := Finset.mem_filter.mp hInnerPair
  obtain ⟨hpFar, _⟩ := Finset.mem_product.mp hPairs
  have hpq := (show compatible b p q from hCompat).1
  have hpPos : 0 < p := (by decide : 0 < 58922351164924629223).trans_le (far_floor b hb p hpFar)
  have hqPos : 0 < q := hpPos.trans hpq
  have hrPos : 0 < r := hqPos.trans hqr
  have hsPos : 0 < s := hrPos.trans hrs
  have htPos : 0 < t := hsPos.trans hst
  have huPos : 0 < u := htPos.trans htu
  have hvPos : 0 < v := huPos.trans huv
  have hwPos : 0 < w := hvPos.trans hvw
  have hwCap := hwHi.le
  have hvCap := hvw.le.trans hwCap
  have huCap := huv.le.trans hvCap
  have htCap := htu.le.trans huCap
  have hsCap := hst.le.trans htCap
  have hrCap := hrs.le.trans hsCap
  have hqCap := hqr.le.trans hrCap
  have hpCap := hpq.le.trans hqCap
  let R0 := coreProducts b
  let R1 := extendProducts R0 p
  let R2 := extendProducts R1 q
  let R3 := extendProducts R2 r
  let R4 := extendProducts R3 s
  let R5 := extendProducts R4 t
  let R6 := extendProducts R5 u
  let R7 := extendProducts R6 v
  let R8 := extendProducts R7 w
  change gapRatio R8 < 2 at hRaw8
  change seedRatio 382 78 * gapRatio R8 ≤ eightGap
  by_contra! hTooHigh
  have hD0 := core_den_pos b
  have hD1 : 0 < R1.2 := next_den_pos hD0 hpPos
  have hD2 : 0 < R2.2 := next_den_pos hD1 hqPos
  have hD3 : 0 < R3.2 := next_den_pos hD2 hrPos
  have hD4 : 0 < R4.2 := next_den_pos hD3 hsPos
  have hD5 : 0 < R5.2 := next_den_pos hD4 htPos
  have hD6 : 0 < R6.2 := next_den_pos hD5 huPos
  have hD7 : 0 < R7.2 := next_den_pos hD6 hvPos
  have hD8 : 0 < R8.2 := next_den_pos hD7 hwPos
  have hRaw7 : gapRatio R7 < 2 := raw_lt_of_extend hwPos hRaw8
  have hRaw6 : gapRatio R6 < 2 := raw_lt_of_extend hvPos hRaw7
  have hRaw5 : gapRatio R5 < 2 := raw_lt_of_extend huPos hRaw6
  have hRaw4 : gapRatio R4 < 2 := raw_lt_of_extend htPos hRaw5
  have hRaw3 : gapRatio R3 < 2 := raw_lt_of_extend hsPos hRaw4
  have hRaw2 : gapRatio R2 < 2 := raw_lt_of_extend hrPos hRaw3
  have hRaw1 : gapRatio R1 < 2 := raw_lt_of_extend hqPos hRaw2
  have hN8 : eightGap ≤ seedRatio 382 78 * gapRatio R8 * W w ^ 0 := by
    simpa only [pow_zero, mul_one] using hTooHigh.le
  have hN7 : eightGap ≤ seedRatio 382 78 * gapRatio R7 * W v ^ 1 :=
    near_of_next (R := R7) (k := 0) hvPos hvw.le hN8
  have hN6 : eightGap ≤ seedRatio 382 78 * gapRatio R6 * W u ^ 2 :=
    near_of_next (R := R6) (k := 1) huPos huv.le hN7
  have hN5 : eightGap ≤ seedRatio 382 78 * gapRatio R5 * W t ^ 3 :=
    near_of_next (R := R5) (k := 2) htPos htu.le hN6
  have hN4 : eightGap ≤ seedRatio 382 78 * gapRatio R4 * W s ^ 4 :=
    near_of_next (R := R4) (k := 3) hsPos hst.le hN5
  have hN3 : eightGap ≤ seedRatio 382 78 * gapRatio R3 * W r ^ 5 :=
    near_of_next (R := R3) (k := 4) hrPos hrs.le hN4
  have hN2 : eightGap ≤ seedRatio 382 78 * gapRatio R2 * W q ^ 6 :=
    near_of_next (R := R2) (k := 5) hqPos hqr.le hN3
  have hN1 : eightGap ≤ seedRatio 382 78 * gapRatio R1 * W p ^ 7 :=
    near_of_next (R := R1) (k := 6) hpPos hpq.le hN2
  have hF1 := ten_feasible_of_near hD1 hpPos hpCap hRaw1 hN1
  have hF2 := ten_feasible_of_near hD2 hqPos hqCap hRaw2 hN2
  have hF3 := ten_feasible_of_near hD3 hrPos hrCap hRaw3 hN3
  have hF4 := ten_feasible_of_near hD4 hsPos hsCap hRaw4 hN4
  have hF5 := ten_feasible_of_near hD5 htPos htCap hRaw5 hN5
  have hF6 := ten_feasible_of_near hD6 huPos huCap hRaw6 hN6
  have hF7 := ten_feasible_of_near hD7 hvPos hvCap hRaw7 hN7
  have hF8 := ten_feasible_of_near hD8 hwPos hwCap hRaw8 hN8
  have hC4 := cross_of_near hD4 hsPos hN4
  have hC5 := cross_of_near hD5 htPos hN5
  have hC6 := cross_of_near hD6 huPos hN6
  have hC7 := cross_of_near hD7 hvPos hN7
  have hC8 := cross_of_near hD8 hwPos hN8
  have hSub : ({p,q,r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact hx.elim Or.inl (fun h => h.elim (fun h' => Or.inr (Or.inl h'))
      (fun h' => Or.inr (Or.inr (Or.inl h'))))
  have hHead := ten_prefix_head_mem hb hPair hrList hqr (hrs.trans hsHi)
    (fun c hc x hx y hy => hDisjoint c hc x (hSub hx) y (hSub hy)) hF1 hF2 hF3
  obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hHead
  have hStart := checked_gap_head hb idx
  rw [hIdx] at hStart
  change checkGapTail [stageGapFour b,stageGapFive b,stageGapSix b,stageGapSeven b,stageGapEight b]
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
  obtain ⟨used4,hCheck4,hUsed4⟩ := take_gap_entry (b := b) (S := S) (R := prefixProducts b [p,q,r]) (x := s)
    (prior := [r,q,p]) (last := r) (used := initialUsed b [r,q,p]) (stage := stageGapFour b)
    (later := [stageGapFive b,stageGapSix b,stageGapSeven b,stageGapEight b]) hStart (four_sound b hb)
    (fourth_covered b hb s hsList hsFloor) (nat_raw_lt hD3 hRaw3) hrs hsHi.le hF4 hC4 hPrev
    (initial_recorded b [r,q,p]) hsMem (Or.inl rfl) hDisjoint
  have hPrev4 := prior_cons hPrev hsMem hrs
  obtain ⟨used5,hCheck5,hUsed5⟩ := take_gap_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s]) (x := t)
    (prior := [s,r,q,p]) (last := s) (used := used4) (stage := stageGapFive b)
    (later := [stageGapSix b,stageGapSeven b,stageGapEight b]) hCheck4 (five_sound b hb)
    (fifth_covered b hb t htList (htHi.trans (by decide))) hF4.1 hst htHi.le hF5 hC5 hPrev4
    hUsed4 htMem (Or.inl rfl) hDisjoint
  have hPrev5 := prior_cons hPrev4 htMem hst
  obtain ⟨d6, hKey6, hSource6⟩ := sixth_gap_cover hb huList huHi huEligible
  have hSource6' : d6 = 0 ∨ d6 ∈ ([t,s,r,q,p] : List ℕ) := by
    apply hSource6.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨used6,hCheck6,hUsed6⟩ := take_gap_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t]) (x := u)
    (prior := [t,s,r,q,p]) (last := t) (used := used5) (stage := stageGapSix b)
    (later := [stageGapSeven b,stageGapEight b]) hCheck5 (sixth_gap_sound hb)
    hKey6 hF5.1 htu huHi.le hF6 hC6 hPrev5
    hUsed5 huMem hSource6' hDisjoint
  have hPrev6 := prior_cons hPrev5 huMem htu
  obtain ⟨d7, hKey7, hSource7⟩ := seventh_gap_cover hb hvList hvHi hvEligible
  have hSource7' : d7 = 0 ∨ d7 ∈ ([u,t,s,r,q,p] : List ℕ) := by
    apply hSource7.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨used7,hCheck7,hUsed7⟩ := take_gap_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u]) (x := v)
    (prior := [u,t,s,r,q,p]) (last := u) (used := used6) (stage := stageGapSeven b)
    (later := [stageGapEight b]) hCheck6 (seventh_gap_sound hb)
    hKey7 hF6.1 huv hvHi.le hF7 hC7 hPrev6
    hUsed6 hvMem hSource7' hDisjoint
  have hPrev7 := prior_cons hPrev6 hvMem huv
  obtain ⟨d, hKey, hSource⟩ := eighth_covered hb hwList hwEligible
  have hSource' : d = 0 ∨ d ∈ ([v,u,t,s,r,q,p] : List ℕ) := by
    apply hSource.imp_right
    intro hEarlier
    simp only [Finset.mem_insert, Finset.mem_singleton] at hEarlier
    rcases hEarlier with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨_,hCheck8,_⟩ := take_gap_entry (b := b) (S := S) (R := prefixProducts b [p,q,r,s,t,u,v]) (x := w)
    (prior := [v,u,t,s,r,q,p]) (last := v) (used := used7) (stage := stageGapEight b)
    (later := []) hCheck7 (eight_sound b hb) hKey
    hF7.1 hvw hwHi.le hF8 hC8 hPrev7 hUsed7 hwMem hSource' hDisjoint
  exact (not_le_of_gt hTooHigh) (gap_of_cross hD8 (of_decide_eq_true hCheck8))

end OMA.Erdos1052Z11EightPrefixGapSieve
