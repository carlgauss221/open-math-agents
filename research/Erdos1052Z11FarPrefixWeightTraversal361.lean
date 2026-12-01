import Erdos1052Z11FarPrefixRankData361
import Erdos1052Z11FarPrefixAbundanceGate361Data
import Erdos1052Z11TenPrefixRanges

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11FarPrefixRankData361 (farPrefixRows361 farPrefixTailCap361)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361
  (farPrefixAlpha361 farPrefixBeta361 farPrefixGate361)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

/-- Restrict a sorted rank list to its abundance window and the required weight. -/
def farPrefixChoices361 (b k prev : ℕ) (R : ℕ × ℕ) (acc : ℕ) : List (ℕ × ℕ) :=
  if R.1 < 2 * R.2 then
    let lo := max prev (lowerThreshold R)
    let candidates := (farPrefixRows361 b k).dropWhile (fun row => decide (row.1 ≤ lo))
    let gap := farPrefixAlpha361 R - farPrefixBeta361 R
    let bounded := if gap = 0 then candidates
      else
        let hi := ((15 - k) * farPrefixAlpha361 R) / gap
        candidates.takeWhile (fun row => decide (row.1 + 1 ≤ hi))
    bounded.filter (fun row => decide (362 ≤ acc + row.2 + farPrefixTailCap361 k row.1))
  else []

/-- An exterior of the missing valuation cannot satisfy the final abundance bound. -/
def farPrefixLeafCheck361 (R : ℕ × ℕ) (acc : ℕ) : Bool :=
  decide (6 * farPrefixAlpha361 R <
    (farPrefixAlpha361 R - farPrefixBeta361 R) * 2 ^ (362 - acc))

def farPrefixWeightCheck361 (b : ℕ) : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, R, acc => farPrefixLeafCheck361 R acc
  | fuel + 1, k, prev, R, acc =>
    (farPrefixChoices361 b k prev R acc).all fun row =>
      farPrefixWeightCheck361 b fuel (k + 1) row.1 (extendProducts R row.1) (acc + row.2)

def farPrefixProfileCheck361 (b : ℕ) : Bool :=
  farPrefixWeightCheck361 b 8 1 0 (coreProducts b) 0

/-- Join successful checks over segments of a single rank's choices. -/
theorem far_prefix_choice_checks_append_361 {check : ℕ × ℕ → Bool} {xs ys : List (ℕ × ℕ)}
    (left : xs.all check = true) (right : ys.all check = true) :
    (xs ++ ys).all check = true := by
  rw [List.all_append, left, right]
  rfl

theorem far_prefix_weight_check_of_choices_361 {b fuel k prev acc : ℕ} {R : ℕ × ℕ}
    {rows : List (ℕ × ℕ)} (hRows : farPrefixChoices361 b k prev R acc = rows)
    (hCheck : rows.all (fun row => farPrefixWeightCheck361 b fuel (k + 1) row.1
      (extendProducts R row.1) (acc + row.2)) = true) :
    farPrefixWeightCheck361 b (fuel + 1) k prev R acc = true := by
  unfold farPrefixWeightCheck361
  rw [hRows]
  exact hCheck

private theorem mem_after_drop_361 {rows : List (ℕ × ℕ)} {row : ℕ × ℕ} {lo : ℕ}
    (hMem : row ∈ rows) (hLo : lo < row.1) :
    row ∈ rows.dropWhile (fun x => decide (x.1 ≤ lo)) := by
  induction rows with
  | nil => simp at hMem
  | cons head tail ih =>
    by_cases hHead : head.1 ≤ lo
    · rw [List.dropWhile_cons_of_pos (p := fun (x : ℕ × ℕ) => decide (x.1 ≤ lo)) (decide_eq_true hHead)]
      apply ih
      rcases List.mem_cons.mp hMem with hEq | hTail
      · subst head
        exact (hLo.not_ge hHead).elim
      · exact hTail
    · rw [List.dropWhile_cons_of_neg (by simpa only [decide_eq_true_eq] using hHead)]
      exact hMem

private theorem mem_before_cut_361 {rows : List (ℕ × ℕ)} {row : ℕ × ℕ} {hi : ℕ}
    (hSorted : rows.Pairwise (fun a b => a.1 ≤ b.1)) (hMem : row ∈ rows)
    (hHi : row.1 + 1 ≤ hi) :
    row ∈ rows.takeWhile (fun x => decide (x.1 + 1 ≤ hi)) := by
  induction rows with
  | nil => simp at hMem
  | cons head tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    rcases List.mem_cons.mp hMem with hEq | hIn
    · subst head
      rw [List.takeWhile_cons_of_pos (p := fun (x : ℕ × ℕ) => decide (x.1 + 1 ≤ hi)) (decide_eq_true hHi)]
      exact List.mem_cons_self
    · have hHi' := (Nat.succ_le_succ (hHead row hIn)).trans hHi
      rw [List.takeWhile_cons_of_pos (p := fun (x : ℕ × ℕ) => decide (x.1 + 1 ≤ hi)) (decide_eq_true hHi')]
      exact List.mem_cons_of_mem _ (ih hTail hIn)

private theorem lower_threshold_of_gate_361 {R : ℕ × ℕ} {rest x : ℕ}
    (hGate : farPrefixGate361 R rest x) : R.1 < 2 * R.2 ∧ lowerThreshold R < x := by
  have hLower := hGate.1
  have hRaw := (Nat.mul_le_mul_left R.1 (Nat.le_succ x)).trans_lt hLower
  have hProper : R.1 < 2 * R.2 := Nat.lt_of_mul_lt_mul_right hRaw
  refine ⟨hProper, (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hProper)).mpr ?_⟩
  have hSplit : x * (2 * R.2 - R.1) + R.1 * x = (2 * R.2) * x := by
    rw [Nat.mul_comm x, ← Nat.add_mul, Nat.sub_add_cancel hProper.le]
  rw [Nat.mul_add, Nat.mul_one] at hLower
  omega

theorem far_prefix_row_mem_choices_361 {b k prev acc : ℕ} {R : ℕ × ℕ} {row : ℕ × ℕ}
    (hSorted : (farPrefixRows361 b k).Pairwise (fun a b => a.1 ≤ b.1))
    (hMem : row ∈ farPrefixRows361 b k) (hOrder : prev < row.1)
    (hGate : farPrefixGate361 R (15 - k) row.1)
    (hWeight : 362 ≤ acc + row.2 + farPrefixTailCap361 k row.1) :
    row ∈ farPrefixChoices361 b k prev R acc := by
  obtain ⟨hProper, hLower⟩ := lower_threshold_of_gate_361 hGate
  let lo := max prev (lowerThreshold R)
  let candidates := (farPrefixRows361 b k).dropWhile (fun row => decide (row.1 ≤ lo))
  let gap := farPrefixAlpha361 R - farPrefixBeta361 R
  have hLo : lo < row.1 := max_lt hOrder hLower
  have hIn : row ∈ candidates := mem_after_drop_361 hMem hLo
  have hSorted' : candidates.Pairwise (fun a b => a.1 ≤ b.1) :=
    hSorted.sublist (List.dropWhile_sublist _)
  have hUpper : row ∈ (if gap = 0 then candidates
      else candidates.takeWhile (fun a => decide (a.1 + 1 ≤
        (15 - k) * farPrefixAlpha361 R / gap))) := by
    by_cases hZero : gap = 0
    · simpa only [if_pos hZero] using hIn
    · rw [if_neg hZero]
      apply mem_before_cut_361 hSorted' hIn
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hZero)).mpr
      simpa only [gap, Nat.mul_comm (row.1 + 1)] using hGate.2
  rw [farPrefixChoices361, if_pos hProper]
  exact List.mem_filter.mpr ⟨hUpper, decide_eq_true hWeight⟩

/-- A permitted initial segment of weighted rows, including bounds for its omitted tail. -/
def FarPrefixPath361 (b : ℕ) :
    ℕ → ℕ → (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, _, [] => True
  | k, prev, R, lastWeight, row :: rest =>
    row ∈ farPrefixRows361 b k ∧ prev < row.1 ∧ farPrefixGate361 R (15 - k) row.1 ∧
      (rest.map Prod.snd).sum + lastWeight ≤ farPrefixTailCap361 k row.1 ∧
      FarPrefixPath361 b (k + 1) row.1 (extendProducts R row.1) lastWeight rest

theorem far_prefix_no_high_weight_of_check_361
    {b k prev acc y : ℕ} {R : ℕ × ℕ} {rows : List (ℕ × ℕ)}
    (hCheck : farPrefixWeightCheck361 b rows.length k prev R acc = true)
    (hSorted : ∀ j, k ≤ j → j < k + rows.length →
      (farPrefixRows361 b j).Pairwise (fun a b => a.1 ≤ b.1))
    (hPath : FarPrefixPath361 b k prev R (padicValNat 2 (y + 1)) rows)
    (hLast : farPrefixGate361 (rows.foldl (fun r row => extendProducts r row.1) R) 6 y)
    (hHeavy : 362 ≤ acc + (rows.map Prod.snd).sum + padicValNat 2 (y + 1)) : False := by
  induction rows generalizing k prev R acc with
  | nil =>
    have hNeed : 362 - acc ≤ padicValNat 2 (y + 1) := by
      simp only [List.map_nil, List.sum_nil, add_zero] at hHeavy
      omega
    have hDvd : (2 : ℕ) ^ (362 - acc) ∣ y + 1 :=
      (pow_dvd_pow 2 hNeed).trans pow_padicValNat_dvd
    have hPow := Nat.le_of_dvd (Nat.succ_pos y) hDvd
    have hReject : 6 * farPrefixAlpha361 R <
        (farPrefixAlpha361 R - farPrefixBeta361 R) * 2 ^ (362 - acc) :=
      of_decide_eq_true hCheck
    exact (hReject.trans_le ((Nat.mul_le_mul_left _ hPow).trans hLast.2)).false
  | cons row rows ih =>
    obtain ⟨hMem, hOrder, hGate, hCap, hTail⟩ := hPath
    have hWeight : 362 ≤ acc + row.2 + farPrefixTailCap361 k row.1 := by
      simp only [List.map_cons, List.sum_cons] at hHeavy
      omega
    have hSorted' : (farPrefixRows361 b k).Pairwise (fun a b => a.1 ≤ b.1) :=
      hSorted k le_rfl (by simp)
    have hChoice := far_prefix_row_mem_choices_361 hSorted' hMem hOrder hGate hWeight
    have hChild := List.all_eq_true.mp hCheck row hChoice
    apply ih hChild (fun j hj hj' => hSorted j (by omega) (by simp; omega)) hTail hLast
    simp only [List.map_cons, List.sum_cons] at hHeavy
    omega

#print axioms far_prefix_row_mem_choices_361
#print axioms far_prefix_no_high_weight_of_check_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
