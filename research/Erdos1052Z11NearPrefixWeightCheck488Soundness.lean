import Erdos1052Z11NearPrefixWeightTraversal488
import Erdos1052Z11NearPrefixScoreTrees488Checks
import Erdos1052Z11NearPrefixTailCoverage488
import Erdos1052Z11FarPrefixWeightCheck361Soundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearPrefixRankData488
  (nearPrefixRows488 nearPrefixTailCap488 near_prefix_score_le_tail_cap_488
   nearPrefixHeadFirsts488 nearPrefixHeadSeconds488 nearPrefixHeadRowsAtSecond488)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361
  (farPrefixAlpha361 farPrefixBeta361 farPrefixGate361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private lower_threshold_of_gate_361 from Erdos1052Z11FarPrefixWeightTraversal361
open private nine_entries_361 from Erdos1052Z11FarPrefixWeightCheck361Soundness

set_option maxRecDepth 14000
set_option maxHeartbeats 14000000

private theorem near_prefix_scored_choice_488 {k x a prev acc : ℕ} {R : ℕ × ℕ}
    (hkLo : 5 ≤ k) (hkHi : k ≤ 8) (hRow : (x,a) ∈ nearPrefixRows488 k)
    (hOrder : prev < x) (hGate : farPrefixGate361 R (14 - k) x)
    (hWeight : 489 - (acc + 125) ≤ a + nearPrefixTailCap488 k x) :
    (x,a,a + nearPrefixTailCap488 k x) ∈ nearPrefixLateChoices488 k prev R acc := by
  obtain ⟨hProper,hLower⟩ := lower_threshold_of_gate_361 hGate
  have hTree := near_prefix_score_tree_valid_488 hkLo hkHi
  have hMem := near_prefix_scored_row_mem_488 hkLo hkHi hRow
  have hBounds := prefix_score_tree_bounds_of_mem_488 hTree hMem
  have hLo : max prev (lowerThreshold R) < x := max_lt hOrder hLower
  let gap := farPrefixAlpha361 R - farPrefixBeta361 R
  have hUpper : x + 1 ≤ (if gap = 0 then (nearPrefixScoreTree488 k).box.high + 1
      else (14 - k) * farPrefixAlpha361 R / gap) := by
    split
    · exact Nat.succ_le_succ hBounds.2.1
    · rename_i hGap
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hGap)).mpr
      simpa only [gap, Nat.mul_comm (x + 1)] using hGate.2
  rw [nearPrefixLateChoices488, if_pos hProper]
  exact prefix_score_mem_select_488 hTree hMem hLo hUpper hWeight

/-- The ranked and ordered tail selected after the exact first-four tuple. -/
def NearPrefixLatePath488 : ℕ → ℕ → (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | _, _, _, [] => True
  | k, prev, R, (x,a) :: rest =>
    (x,a) ∈ nearPrefixRows488 k ∧ prev < x ∧ farPrefixGate361 R (14 - k) x ∧
      NearPrefixLatePath488 (k + 1) x (extendProducts R x) rest

private theorem near_prefix_weight_le_tail_cap_488 {k prev : ℕ} {R : ℕ × ℕ} {rows : List (ℕ × ℕ)}
    (hk : 5 ≤ k) (hSize : k + rows.length = 8)
    (hPath : NearPrefixLatePath488 (k + 1) prev R rows) :
    (rows.map Prod.snd).sum ≤ nearPrefixTailCap488 k prev := by
  induction rows generalizing k prev R with
  | nil => exact Nat.zero_le _
  | cons row rest ih =>
    obtain ⟨hRow,hOrder,_,hRest⟩ := hPath
    simp only [List.length_cons] at hSize
    have hTail := ih (k := k + 1) (by omega) (by omega) hRest
    have hStep := near_prefix_score_le_tail_cap_488 hk (by omega) hOrder hRow
    exact (Nat.add_le_add_left hTail row.2).trans hStep

private theorem near_prefix_late_no_heavy_488 {k prev acc y : ℕ} {R : ℕ × ℕ}
    {rows : List (ℕ × ℕ)} (hk : 5 ≤ k) (hSize : k + rows.length = 9)
    (hCheck : nearPrefixLateCheck488 rows.length k prev R acc = true)
    (hPath : NearPrefixLatePath488 k prev R rows)
    (hLast : farPrefixGate361 (rows.foldl (fun r row => extendProducts r row.1) R) 5 y)
    (hZ : nearPrefixWeight488 y ≤ 125)
    (hHeavy : 489 ≤ acc + (rows.map Prod.snd).sum + nearPrefixWeight488 y) : False := by
  induction rows generalizing k prev R acc with
  | nil =>
    have hNeed : 489 - acc ≤ padicValNat 2 (y + 1) := by
      simp only [List.map_nil, List.sum_nil, add_zero, nearPrefixWeight488] at hHeavy
      omega
    have hDvd : (2 : ℕ) ^ (489 - acc) ∣ y + 1 :=
      (pow_dvd_pow 2 hNeed).trans pow_padicValNat_dvd
    have hPow := Nat.le_of_dvd (Nat.succ_pos y) hDvd
    have hReject : 5 * farPrefixAlpha361 R <
        (farPrefixAlpha361 R - farPrefixBeta361 R) * 2 ^ (489 - acc) :=
      of_decide_eq_true hCheck
    exact (hReject.trans_le ((Nat.mul_le_mul_left _ hPow).trans hLast.2)).false
  | cons row rest ih =>
    obtain ⟨hRow,hOrder,hGate,hTail⟩ := hPath
    simp only [List.length_cons] at hSize
    have hTailCap := near_prefix_weight_le_tail_cap_488 hk (by omega) hTail
    have hScore : 489 - (acc + 125) ≤ row.2 + nearPrefixTailCap488 k row.1 := by
      simp only [List.map_cons, List.sum_cons] at hHeavy
      omega
    have hChosen := near_prefix_scored_choice_488 hk (by omega) hRow hOrder hGate hScore
    have hNext := List.all_eq_true.mp hCheck _ hChosen
    apply ih (k := k + 1) (acc := acc + row.2) (by omega) (by omega)
      hNext hTail hLast
    simp only [List.map_cons, List.sum_cons] at hHeavy
    omega

private theorem near_prefix_head_check_of_profile_488 {b c p q r s : ℕ}
    (hCheck : nearPrefixProfileCheck488 b c = true)
    (hFirst : p ∈ nearPrefixHeadFirsts488 b c) (hSecond : q ∈ nearPrefixHeadSeconds488 b c p)
    (hHead : (r,s) ∈ nearPrefixHeadRowsAtSecond488 b c p q)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hGateP : farPrefixGate361 (nearPrefixProducts b c []) 13 p)
    (hGateQ : farPrefixGate361 (nearPrefixProducts b c [p]) 12 q)
    (hGateR : farPrefixGate361 (nearPrefixProducts b c [p,q]) 11 r)
    (hGateS : farPrefixGate361 (nearPrefixProducts b c [p,q,r]) 10 s) :
    nearPrefixHeadCheck488 b c p q r s = true := by
  obtain ⟨r',hr',hrs'⟩ := List.mem_flatMap.mp hHead
  obtain ⟨s',hs',hEq⟩ := List.mem_map.mp hrs'
  obtain ⟨hEqR,hEqS⟩ : r' = r ∧ s' = s := Prod.mk.inj hEq
  rw [hEqR] at hr' hs'
  rw [hEqS] at hs'
  have hp : p ∈ nearPrefixFirstChoices488 b c :=
    List.mem_filter.mpr ⟨hFirst, decide_eq_true hGateP⟩
  have hq : q ∈ nearPrefixSecondChoices488 b c p :=
    List.mem_filter.mpr ⟨hSecond, decide_eq_true ⟨hpq,hGateQ⟩⟩
  have hr : r ∈ nearPrefixThirdChoices488 b c p q :=
    List.mem_filter.mpr ⟨hr', decide_eq_true ⟨hqr,hGateR⟩⟩
  have hs : s ∈ nearPrefixFourthChoices488 b c p q r :=
    List.mem_filter.mpr ⟨hs', decide_eq_true ⟨hrs,hGateS⟩⟩
  have hAtP := List.all_eq_true.mp hCheck p hp
  have hAtQ := List.all_eq_true.mp hAtP q hq
  have hAtR := List.all_eq_true.mp hAtQ r hr
  exact List.all_eq_true.mp hAtR s hs

theorem near_prefix_nine_weight_le_488_of_check {b c : ℕ} {xs : List ℕ}
    (hCheck : nearPrefixProfileCheck488 b c = true)
    (_hb : b ∈ partners) (_hc : c ∈ closePrimes)
    (hLen : xs.length = 9) (hOrdered : (0 :: xs).IsChain (· < ·))
    (hFirst : xs[0]! ∈ nearPrefixHeadFirsts488 b c)
    (hSecond : xs[1]! ∈ nearPrefixHeadSeconds488 b c xs[0]!)
    (hHead : (xs[2]!, xs[3]!) ∈ nearPrefixHeadRowsAtSecond488 b c xs[0]! xs[1]!)
    (hRows : ∀ i, 4 ≤ i → i < 8 →
      (xs[i]!, padicValNat 2 (xs[i]! + 1)) ∈ nearPrefixRows488 (i + 1))
    (hGate : ∀ i (hi : i < xs.length), farPrefixGate361 (nearPrefixProducts b c (xs.take i))
      (13 - i) xs[i])
    (hZWeight : padicValNat 2 (xs[8]! + 1) ≤ 125) :
    padicValNat 2 (c + 1) + (xs.map (fun x => padicValNat 2 (x + 1))).sum ≤ 488 := by
  obtain ⟨p,q,r,s,t,u,v,w,y,rfl⟩ := nine_entries_361 hLen
  have hChain : 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y := by
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hOrdered
  obtain ⟨_,hpq,hqr,hrs,hst,htu,huv,hvw,_⟩ := hChain
  have hHeadCheck := near_prefix_head_check_of_profile_488
    (b := b) (c := c) (p := p) (q := q) (r := r) (s := s)
    hCheck hFirst hSecond hHead hpq hqr hrs
    (hGate 0 (by change (0 : ℕ) < 9; decide)) (hGate 1 (by change (1 : ℕ) < 9; decide)) (hGate 2 (by change (2 : ℕ) < 9; decide)) (hGate 3 (by change (3 : ℕ) < 9; decide))
  let rows := [(t, nearPrefixWeight488 t), (u, nearPrefixWeight488 u),
    (v, nearPrefixWeight488 v), (w, nearPrefixWeight488 w)]
  let R := nearPrefixProducts b c [p,q,r,s]
  let acc := ([p,q,r,s].map nearPrefixWeight488).sum + nearPrefixWeight488 c
  have hPath : NearPrefixLatePath488 5 s R rows :=
    ⟨hRows 4 (by decide) (by decide), hst, hGate 4 (by change (4 : ℕ) < 9; decide),
      hRows 5 (by decide) (by decide), htu, hGate 5 (by change (5 : ℕ) < 9; decide),
      hRows 6 (by decide) (by decide), huv, hGate 6 (by change (6 : ℕ) < 9; decide),
      hRows 7 (by decide) (by decide), hvw, hGate 7 (by change (7 : ℕ) < 9; decide), trivial⟩
  by_contra! hHeavy
  have hSum : (rows.map Prod.snd).sum = ([t,u,v,w].map nearPrefixWeight488).sum := rfl
  have hTotal : 489 ≤ acc + (rows.map Prod.snd).sum + nearPrefixWeight488 y := by
    rw [hSum]
    simp only [acc, nearPrefixWeight488, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hHeavy ⊢
    omega
  exact near_prefix_late_no_heavy_488 (k := 5) (prev := s) (acc := acc) (y := y)
    (R := R) (rows := rows) (by decide) (by change 5 + 4 = 9; decide) hHeadCheck hPath
    (hGate 8 (by change (8 : ℕ) < 9; decide)) hZWeight hTotal

#print axioms near_prefix_nine_weight_le_488_of_check

end OMA.Erdos1052Z11NearPrefixWeightCheck488
