import Erdos1052Z11NearExactTwelveEighthCriticalTraversal
import Erdos1052Z11CriticalFloorBounds

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTree)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearFourthThresholds (criticalGap criticalLower)
open OMA.Erdos1052Z11CriticalFloorBounds
  (floorWindowLower floorWindowUpperDenominator floorWindowUpper
    floor_window_lower_le critical_lower_le_floor_window_upper)

/-- Use rounded thresholds to verify a larger interval with smaller arithmetic. -/
def floorLeaf (tree : CoreTree) (t v : ℕ) : Bool :=
  let lo := floorWindowLower t v
  if lo ≤ 5 * 10 ^ 30 then
    decide (0 < floorWindowUpperDenominator t v criticalK) &&
      coreGapOK tree (max v lo) (min (201 * 10 ^ 29 - 1) (floorWindowUpper t v criticalK))
  else true

private def floorSeventhChoices (b c u : ℕ) (R6 : ℕ × ℕ) : List ℕ :=
  coreTreeWindow (beforeEighthTree b c) (max u (lowerThreshold R6))
    (min (stageCut 5 2 R6) (851 * 10 ^ 27 - 1))

def floorAfterSixth (b c u : ℕ) (R6 : ℕ × ℕ) : Bool :=
  let t := lowerThreshold R6
  if t ≤ 17 * 10 ^ 28 then
    (floorSeventhChoices b c u R6).all (floorLeaf (WTree b c) t)
  else true

def floorAtFifth (b c p q r s t : ℕ) (R5 : ℕ × ℕ) : Bool :=
  (criticalSixthChoices b c p q r s t R5).all fun u =>
    floorAfterSixth b c u (extendProducts R5 u)

def floorAtFourth (b c p q r s : ℕ) (R4 : ℕ × ℕ) : Bool :=
  (criticalFifthChoices b c p q r s R4).all fun t =>
    floorAtFifth b c p q r s t (extendProducts R4 t)

def floorHeadCheck (b c : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let (p,q,r) := head
  let R3 := nearPrefixProducts b c [p,q,r]
  (criticalFourthChoices b c p q r R3).all fun s =>
    floorAtFourth b c p q r s (extendProducts R3 s)

private theorem gap_ok_of_le {tree : CoreTree} {lo hi : ℕ} (h : hi ≤ lo) :
    coreGapOK tree lo hi = true := by
  induction tree with
  | leaf xs =>
    unfold coreGapOK
    apply List.all_eq_true.mpr
    intro x _
    by_cases hxl : x ≤ lo
    · exact decide_eq_true (Or.inl hxl)
    · exact decide_eq_true (Or.inr (h.trans_lt (Nat.lt_of_not_ge hxl)))
  | branch _ pivot left right ihLeft ihRight =>
    unfold coreGapOK
    by_cases hL : hi < pivot
    · rw [if_pos hL]
      exact ihLeft
    · rw [if_neg hL, if_pos ((Nat.le_of_not_gt hL).trans h)]
      exact ihRight

private theorem gap_ok_of_subwindow {tree : CoreTree} {lo hi lo' hi' : ℕ}
    (hLo : lo ≤ lo') (hHi : hi' ≤ hi) (h : coreGapOK tree lo hi = true) :
    coreGapOK tree lo' hi' = true := by
  induction tree with
  | leaf xs =>
    unfold coreGapOK at h ⊢
    apply List.all_eq_true.mpr
    intro x hx
    rcases of_decide_eq_true (List.all_eq_true.mp h x hx) with hL | hR
    · exact decide_eq_true (Or.inl (hL.trans hLo))
    · exact decide_eq_true (Or.inr (hHi.trans_lt hR))
  | branch _ pivot left right ihLeft ihRight =>
    unfold coreGapOK at h ⊢
    by_cases hL : hi < pivot
    · rw [if_pos hL] at h
      rw [if_pos (hHi.trans_lt hL)]
      exact ihLeft h
    · rw [if_neg hL] at h
      by_cases hR : pivot ≤ lo
      · rw [if_pos hR] at h
        have hR' := hR.trans hLo
        by_cases hL' : hi' < pivot
        · rw [if_pos hL']
          exact gap_ok_of_le (hL'.le.trans hR')
        · rw [if_neg hL', if_pos hR']
          exact ihRight h
      · simp only [if_neg hR, Bool.false_eq_true] at h

private theorem critical_upper_eq_zero_of_raw_ge {A B v : ℕ}
    (hRaw : 2 * (B * v) ≤ A * (v + 1)) :
    criticalEighthUpper (extendProducts (A, B) v) = 0 := by
  have hRight : criticalGap (extendProducts (A, B) v) criticalK = 0 := by
    apply Nat.sub_eq_zero_of_le
    change 2 * (criticalK + 1) * (B * v) ≤ (criticalK + 2) * (A * (v + 1))
    calc
      _ = (criticalK + 1) * (2 * (B * v)) := by ring
      _ ≤ (criticalK + 1) * (A * (v + 1)) := Nat.mul_le_mul_left _ hRaw
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold criticalEighthUpper criticalLower
  rw [hRight, Nat.div_zero, zero_min]

private theorem seventh_leaf_of_floor {tree : CoreTree} {R6 : ℕ × ℕ} {v : ℕ}
    (hFloor : floorLeaf tree (lowerThreshold R6) v = true) :
    seventhLeafCheck tree R6 v = true := by
  obtain ⟨A,B⟩ := R6
  by_cases hT : lowerThreshold (extendProducts (A, B) v) ≤ 5 * 10 ^ 30
  · simp only [seventhLeafCheck, if_pos hT]
    by_cases hRaw : A * (v + 1) < 2 * (B * v)
    · have hAB : A < 2 * B := by
        by_contra! hBad
        exact (not_le_of_gt hRaw) (calc
          2 * (B * v) = (2 * B) * v := by ring
          _ ≤ A * v := Nat.mul_le_mul_right _ hBad
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ v))
      have hFloorLo := floor_window_lower_le hAB hRaw
      have hFloorT := hFloorLo.trans hT
      simp only [floorLeaf, if_pos hFloorT, Bool.and_eq_true, decide_eq_true_eq] at hFloor
      refine gap_ok_of_subwindow (max_le_max le_rfl hFloorLo) ?_ hFloor.2
      unfold criticalEighthUpper
      exact le_min ((min_le_right _ _).trans (min_le_right _ _))
        ((min_le_left _ _).trans (critical_lower_le_floor_window_upper hAB hFloor.1))
    · rw [critical_upper_eq_zero_of_raw_ge (Nat.le_of_not_gt hRaw)]
      exact gap_ok_of_le (Nat.zero_le _)
  · simp only [seventhLeafCheck, if_neg hT]

theorem critical_after_sixth_of_floor {b c u : ℕ} {prior : List ℕ} {R6 : ℕ × ℕ}
    (hFloor : floorAfterSixth b c u R6 = true) :
    criticalAfterSixth b c prior u R6 = true := by
  by_cases hT : lowerThreshold R6 ≤ 17 * 10 ^ 28
  · simp only [criticalAfterSixth, if_pos hT]
    simp only [floorAfterSixth, if_pos hT] at hFloor
    apply List.all_eq_true.mpr
    intro v hv
    have hIn : v ∈ floorSeventhChoices b c u R6 :=
      (List.mem_filter.mp (List.mem_filter.mp hv).1).1
    exact seventh_leaf_of_floor (List.all_eq_true.mp hFloor v hIn)
  · simp only [criticalAfterSixth, if_neg hT]

theorem critical_at_fifth_of_floor {b c p q r s t : ℕ} {R5 : ℕ × ℕ}
    (hFloor : floorAtFifth b c p q r s t R5 = true) :
    criticalAtFifth b c p q r s t R5 = true := by
  apply List.all_eq_true.mpr
  intro u hu
  exact critical_after_sixth_of_floor (List.all_eq_true.mp hFloor u hu)

theorem critical_at_fourth_of_floor {b c p q r s : ℕ} {R4 : ℕ × ℕ}
    (hFloor : floorAtFourth b c p q r s R4 = true) :
    criticalAtFourth b c p q r s R4 = true := by
  apply List.all_eq_true.mpr
  intro t ht
  exact critical_at_fifth_of_floor (List.all_eq_true.mp hFloor t ht)

theorem critical_head_of_floor {b c : ℕ} {head : ℕ × ℕ × ℕ}
    (hFloor : floorHeadCheck b c head = true) : criticalHeadCheck b c head = true := by
  obtain ⟨p,q,r⟩ := head
  apply List.all_eq_true.mpr
  intro s hs
  exact critical_at_fourth_of_floor (List.all_eq_true.mp hFloor s hs)

theorem critical_head_list_of_floor {b c : ℕ} {heads : List (ℕ × ℕ × ℕ)}
    (hFloor : heads.all (floorHeadCheck b c) = true) :
    heads.all (criticalHeadCheck b c) = true :=
  List.all_eq_true.mpr fun h hh => critical_head_of_floor (List.all_eq_true.mp hFloor h hh)

theorem critical_fourth_list_of_floor {b c p q r : ℕ} {R3 : ℕ × ℕ} {xs : List ℕ}
    (hFloor : xs.all (fun s => floorAtFourth b c p q r s (extendProducts R3 s)) = true) :
    xs.all (fun s => criticalAtFourth b c p q r s (extendProducts R3 s)) = true :=
  List.all_eq_true.mpr fun s hs => critical_at_fourth_of_floor (List.all_eq_true.mp hFloor s hs)

theorem critical_fifth_list_of_floor {b c p q r s : ℕ} {R4 : ℕ × ℕ} {xs : List ℕ}
    (hFloor : xs.all (fun t => floorAtFifth b c p q r s t (extendProducts R4 t)) = true) :
    xs.all (fun t => criticalAtFifth b c p q r s t (extendProducts R4 t)) = true :=
  List.all_eq_true.mpr fun t ht => critical_at_fifth_of_floor (List.all_eq_true.mp hFloor t ht)

theorem critical_sixth_list_of_floor {b c : ℕ} {prior xs : List ℕ} {R5 : ℕ × ℕ}
    (hFloor : xs.all (fun u => floorAfterSixth b c u (extendProducts R5 u)) = true) :
    xs.all (fun u => criticalAfterSixth b c (prior ++ [u]) u (extendProducts R5 u)) = true :=
  List.all_eq_true.mpr fun u hu => critical_after_sixth_of_floor (List.all_eq_true.mp hFloor u hu)

#print axioms critical_head_of_floor
#print axioms critical_head_list_of_floor
#print axioms critical_fourth_list_of_floor
#print axioms critical_fifth_list_of_floor
#print axioms critical_sixth_list_of_floor

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
