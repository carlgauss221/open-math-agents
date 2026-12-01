import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck488Soundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearPrefixRankData488
  (nearPrefixRows488 nearPrefixTailCap488 nearPrefixHeadFirsts488 nearPrefixHeadSeconds488
    nearPrefixHeadRowsAtSecond488)
open OMA.Erdos1052Z11NearPrefixWeightCheck488
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361
  (farPrefixAlpha361 farPrefixBeta361 farPrefixGate361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private lower_threshold_of_gate_361 from Erdos1052Z11FarPrefixWeightTraversal361
open private nine_entries_361 from Erdos1052Z11FarPrefixWeightCheck361Soundness
open private near_prefix_scored_choice_488 from Erdos1052Z11NearPrefixWeightCheck488Soundness
open private near_prefix_weight_le_tail_cap_488 from Erdos1052Z11NearPrefixWeightCheck488Soundness

set_option maxRecDepth 14000
set_option maxHeartbeats 14000000

private theorem near_prefix_leaf_impossible_457 {prev acc y : ℕ} {R : ℕ × ℕ}
    (hCheck : nearPrefixLeafCheck457 prev R acc = true)
    (hOrder : prev < y) (hGate : farPrefixGate361 R 5 y)
    (hCatalogue : y < 10 ^ 30 → y ∈ nearNinePrimeList)
    (hHeavy : 489 ≤ acc + nearPrefixWeight488 y) : False := by
  let gap := farPrefixAlpha361 R - farPrefixBeta361 R
  let lo := max prev (lowerThreshold R)
  let hi := (5 * farPrefixAlpha361 R) / gap
  let block := (2 : ℕ) ^ (489 - acc)
  obtain ⟨hProper, hLower⟩ := lower_threshold_of_gate_361 hGate
  have hLo : lo < y := max_lt hOrder hLower
  have hGap : farPrefixAlpha361 R - farPrefixBeta361 R ≠ 0 := by
    intro hZero
    simp only [nearPrefixLeafCheck457, if_pos hProper, if_pos hZero, Bool.false_eq_true] at hCheck
  have hHi : y + 1 ≤ hi :=
    (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hGap)).mpr
      (by simpa only [gap, Nat.mul_comm (y + 1)] using hGate.2)
  have hNeed : 489 - acc ≤ padicValNat 2 (y + 1) := by
    unfold nearPrefixWeight488 at hHeavy
    omega
  have hDvd : block ∣ y + 1 := (pow_dvd_pow 2 hNeed).trans pow_padicValNat_dvd
  have hBlock : 0 < block := Nat.pow_pos (by decide)
  have hMultiple : (lo + 1) / block < hi / block := by
    obtain ⟨j, hEq⟩ := hDvd
    have hLowerMultiple : lo + 1 < j * block := by
      rw [Nat.mul_comm j block, ← hEq]
      exact Nat.succ_lt_succ hLo
    have hUpperMultiple : j * block ≤ hi := by
      rwa [Nat.mul_comm j block, ← hEq]
    exact ((Nat.div_lt_iff_lt_mul hBlock).mpr hLowerMultiple).trans_le
      ((Nat.le_div_iff_mul_le hBlock).mpr hUpperMultiple)
  unfold nearPrefixLeafCheck457 at hCheck
  simp only [if_pos hProper, if_neg hGap] at hCheck
  change (decide (hi / block ≤ (lo + 1) / block) ||
    (decide (hi ≤ 10 ^ 30) && nearNinePrimeList.all (fun z =>
      decide (z ≤ lo ∨ hi < z + 1 ∨ ¬ block ∣ z + 1)))) = true at hCheck
  rcases Bool.or_eq_true_iff.mp hCheck with hEmpty | hFinite
  · exact hMultiple.not_ge (of_decide_eq_true hEmpty)
  · obtain ⟨hBound, hAll⟩ := Bool.and_eq_true_iff.mp hFinite
    have hyBound : y < 10 ^ 30 := Nat.lt_of_succ_le (hHi.trans (of_decide_eq_true hBound))
    have hReject : y ≤ lo ∨ hi < y + 1 ∨ ¬ block ∣ y + 1 :=
      of_decide_eq_true (List.all_eq_true.mp hAll y (hCatalogue hyBound))
    rcases hReject with hBadLo | hBadHi | hBadWeight
    · exact hLo.not_ge hBadLo
    · exact hBadHi.not_ge hHi
    · exact hBadWeight hDvd

private def NearPrefixVetoPath457 (veto : Bool) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | k, row :: rows =>
    ¬ (veto = true ∧ k = 6 ∧ row.1 = 1915688278889500021618687) ∧
      NearPrefixVetoPath457 veto (k + 1) rows

private theorem near_prefix_late_no_heavy_457 {veto : Bool} {k prev acc y : ℕ} {R : ℕ × ℕ}
    {rows : List (ℕ × ℕ)} (hk : 5 ≤ k) (hSize : k + rows.length = 9)
    (hCheck : nearPrefixLateCheck457 veto rows.length k prev R acc = true)
    (hPath : NearPrefixLatePath488 k prev R rows) (hVeto : NearPrefixVetoPath457 veto k rows)
    (hLast : farPrefixGate361 (rows.foldl (fun r row => extendProducts r row.1) R) 5 y)
    (hLastOrder : rows.foldl (fun _ row => row.1) prev < y)
    (hCatalogue : y < 10 ^ 30 → y ∈ nearNinePrimeList)
    (hZ : nearPrefixWeight488 y ≤ 125)
    (hHeavy : 489 ≤ acc + (rows.map Prod.snd).sum + nearPrefixWeight488 y) : False := by
  induction rows generalizing k prev R acc with
  | nil =>
    exact near_prefix_leaf_impossible_457 hCheck hLastOrder hLast hCatalogue (by simpa using hHeavy)
  | cons row rest ih =>
    obtain ⟨hRow,hOrder,hGate,hTail⟩ := hPath
    obtain ⟨hStepAllowed,hTailAllowed⟩ := hVeto
    simp only [List.length_cons] at hSize
    have hTailCap := near_prefix_weight_le_tail_cap_488 hk (by omega) hTail
    have hScore : 489 - (acc + 125) ≤ row.2 + nearPrefixTailCap488 k row.1 := by
      simp only [List.map_cons, List.sum_cons] at hHeavy
      omega
    have hChosen := near_prefix_scored_choice_488 hk (by omega) hRow hOrder hGate hScore
    have hChosen457 : (row.1,row.2,row.2 + nearPrefixTailCap488 k row.1) ∈
        nearPrefixLateChoices457 veto k prev R acc := by
      refine List.mem_filter.mpr ⟨hChosen, ?_⟩
      cases veto with
      | false => rfl
      | true =>
        have hNo : ¬ (k = 6 ∧ row.1 = 1915688278889500021618687) :=
          fun h => hStepAllowed ⟨rfl, h⟩
        simp [hNo]
    have hNext := List.all_eq_true.mp hCheck _ hChosen457
    apply ih (k := k + 1) (acc := acc + row.2) (by omega) (by omega)
      hNext hTail hTailAllowed hLast hLastOrder
    simp only [List.map_cons, List.sum_cons] at hHeavy
    omega

private theorem near_prefix_head_check_of_profile_457 {b c p q r s : ℕ}
    (hCheck : nearPrefixProfileCheck457 b c = true)
    (hFirst : p ∈ nearPrefixHeadFirsts488 b c) (hSecond : q ∈ nearPrefixHeadSeconds488 b c p)
    (hHead : (r,s) ∈ nearPrefixHeadRowsAtSecond488 b c p q)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hGateP : farPrefixGate361 (nearPrefixProducts b c []) 13 p)
    (hGateQ : farPrefixGate361 (nearPrefixProducts b c [p]) 12 q)
    (hGateR : farPrefixGate361 (nearPrefixProducts b c [p,q]) 11 r)
    (hGateS : farPrefixGate361 (nearPrefixProducts b c [p,q,r]) 10 s) :
    nearPrefixHeadCheck457 b c p q r s = true := by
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

/-- A verified traversal excludes total weight at least 458 for the close prime and the nine ranked exteriors. -/
theorem near_prefix_nine_weight_le_457_of_check {b c : ℕ} {xs : List ℕ}
    (hCheck : nearPrefixProfileCheck457 b c = true)
    (_hb : b ∈ partners) (_hc : c ∈ closePrimes)
    (hLen : xs.length = 9) (hOrdered : (0 :: xs).IsChain (· < ·))
    (hFirst : xs[0]! ∈ nearPrefixHeadFirsts488 b c)
    (hSecond : xs[1]! ∈ nearPrefixHeadSeconds488 b c xs[0]!)
    (hHead : (xs[2]!, xs[3]!) ∈ nearPrefixHeadRowsAtSecond488 b c xs[0]! xs[1]!)
    (hRows : ∀ i, 4 ≤ i → i < 8 →
      (xs[i]!, padicValNat 2 (xs[i]! + 1)) ∈ nearPrefixRows488 (i + 1))
    (hGate : ∀ i (hi : i < xs.length), farPrefixGate361 (nearPrefixProducts b c (xs.take i))
      (13 - i) xs[i])
    (hZWeight : padicValNat 2 (xs[8]! + 1) ≤ 125)
    (hLastCatalogue : xs[8]! < 10 ^ 30 → xs[8]! ∈ nearNinePrimeList)
    (hVetoCompatibility : ¬ (xs[0]! = 117845041088275939327 ∧ xs[1]! = 1684930904856882839551 ∧
      xs[5]! = 1915688278889500021618687)) :
    padicValNat 2 (c + 1) + (xs.map (fun x => padicValNat 2 (x + 1))).sum ≤ 457 := by
  obtain ⟨p,q,r,s,t,u,v,w,y,rfl⟩ := nine_entries_361 hLen
  have hChain : 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y := by
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hOrdered
  obtain ⟨_,hpq,hqr,hrs,hst,htu,huv,hvw,hwy⟩ := hChain
  have hHeadCheck := near_prefix_head_check_of_profile_457
    (b := b) (c := c) (p := p) (q := q) (r := r) (s := s)
    hCheck hFirst hSecond hHead hpq hqr hrs
    (hGate 0 (by change (0 : ℕ) < 9; decide)) (hGate 1 (by change (1 : ℕ) < 9; decide))
    (hGate 2 (by change (2 : ℕ) < 9; decide)) (hGate 3 (by change (3 : ℕ) < 9; decide))
  let rows := [(t, nearPrefixWeight488 t), (u, nearPrefixWeight488 u),
    (v, nearPrefixWeight488 v), (w, nearPrefixWeight488 w)]
  let R := nearPrefixProducts b c [p,q,r,s]
  let acc := ([p,q,r,s].map nearPrefixWeight488).sum + nearPrefixWeight488 c + 31
  have hPath : NearPrefixLatePath488 5 s R rows :=
    ⟨hRows 4 (by decide) (by decide), hst, hGate 4 (by change (4 : ℕ) < 9; decide),
      hRows 5 (by decide) (by decide), htu, hGate 5 (by change (5 : ℕ) < 9; decide),
      hRows 6 (by decide) (by decide), huv, hGate 6 (by change (6 : ℕ) < 9; decide),
      hRows 7 (by decide) (by decide), hvw, hGate 7 (by change (7 : ℕ) < 9; decide), trivial⟩
  have hAllowed : NearPrefixVetoPath457 (nearPrefixVeto457 p q) 5 rows := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · exact fun h => (by decide : (5 : ℕ) ≠ 6) h.2.1
    · rintro ⟨hVeto, _, hU⟩
      obtain ⟨hP, hQ⟩ : p = 117845041088275939327 ∧ q = 1684930904856882839551 :=
        of_decide_eq_true hVeto
      exact hVetoCompatibility ⟨hP, hQ, hU⟩
    · exact fun h => (by decide : (7 : ℕ) ≠ 6) h.2.1
    · exact fun h => (by decide : (8 : ℕ) ≠ 6) h.2.1
  by_contra! hHeavy
  have hSum : (rows.map Prod.snd).sum = ([t,u,v,w].map nearPrefixWeight488).sum := rfl
  have hTotal : 489 ≤ acc + (rows.map Prod.snd).sum + nearPrefixWeight488 y := by
    rw [hSum]
    simp only [acc, nearPrefixWeight488, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hHeavy ⊢
    omega
  exact near_prefix_late_no_heavy_457 (k := 5) (prev := s) (acc := acc) (y := y)
    (R := R) (rows := rows) (by decide) (by change 5 + 4 = 9; decide) hHeadCheck hPath hAllowed
    (hGate 8 (by change (8 : ℕ) < 9; decide)) hwy hLastCatalogue hZWeight hTotal

#print axioms near_prefix_nine_weight_le_457_of_check

end OMA.Erdos1052Z11NearPrefixWeightCheck457
