import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Erdos1052Z11NearExactTwelveEighthCriticalGap

namespace OMA.Erdos1052Z11EighthReciprocal

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (coreGapOK core_gap_excludes)

/-- Append one factor (p + 1) / p to the current ratio. -/
def extendProducts (R : ℕ × ℕ) (p : ℕ) : ℕ × ℕ := (R.1 * (p + 1), R.2 * p)

/-- The distance to two, measured relative to the current numerator. -/
def ratioGap (R : ℕ × ℕ) : ℚ :=
  (2 * (R.2 : ℚ) - (R.1 : ℚ)) / (R.1 : ℚ)

/-- One reciprocal rounded down at a scale of S. -/
def floorScore (S p : ℕ) : ℕ := S / p

def scoreSum (S : ℕ) (xs : List ℕ) : ℕ := (xs.map (floorScore S)).sum

def coreBudget (S : ℕ) (R : ℕ × ℕ) : ℕ := (S * (2 * R.2 - R.1)) / R.1

private def reciprocalSum (xs : List ℕ) : ℚ :=
  (xs.map (fun x : ℕ => 1 / (x : ℚ))).sum

private theorem reciprocalSum_nonneg (xs : List ℕ) : 0 ≤ reciprocalSum xs := by
  induction xs with
  | nil => simp [reciprocalSum]
  | cons x xs ih =>
    simpa only [reciprocalSum, List.map_cons, List.sum_cons] using add_nonneg (by positivity) ih

private theorem gap_step {R : ℕ × ℕ} {p : ℕ} (hA : 0 < R.1) (hp : 0 < p) :
    ratioGap R = ratioGap (extendProducts R p) + 1 / (p : ℚ) +
      ratioGap (extendProducts R p) / (p : ℚ) := by
  have hAq : (0 : ℚ) < R.1 := by exact_mod_cast hA
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  simp only [ratioGap, extendProducts, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem gap_sum_bounds {R : ℕ × ℕ} {xs : List ℕ} {F : ℕ}
    (hA : 0 < R.1) (hF : 0 < F) (hFloors : ∀ x ∈ xs, F ≤ x)
    (hEnd : 0 ≤ ratioGap (xs.foldl extendProducts R)) :
    ratioGap (xs.foldl extendProducts R) + reciprocalSum xs ≤ ratioGap R ∧
      ratioGap R ≤ ratioGap (xs.foldl extendProducts R) + reciprocalSum xs +
        (xs.length : ℚ) * (ratioGap R / (F : ℚ)) := by
  induction xs generalizing R with
  | nil => simp [reciprocalSum]
  | cons p xs ih =>
    have hFp := hFloors p List.mem_cons_self
    have hp : 0 < p := hF.trans_le hFp
    let R' := extendProducts R p
    have hA' : 0 < R'.1 := Nat.mul_pos hA (by omega)
    have hl : ∀ x ∈ xs, F ≤ x := fun x hx => hFloors x (List.mem_cons_of_mem _ hx)
    have hEnd' : 0 ≤ ratioGap (xs.foldl extendProducts R') := hEnd
    obtain ⟨hL,hU⟩ := ih hA' hl hEnd'
    have hSum := reciprocalSum_nonneg xs
    have hGap' : 0 ≤ ratioGap R' := by linarith
    have hStep := gap_step hA hp
    change ratioGap R = ratioGap R' + 1 / (p : ℚ) + ratioGap R' / (p : ℚ) at hStep
    have hR := div_nonneg hGap' (by positivity : (0 : ℚ) ≤ p)
    have hFrac : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    have hMon : ratioGap R' ≤ ratioGap R := by linarith
    have hFq : (0 : ℚ) < F := by exact_mod_cast hF
    have hFpq : (F : ℚ) ≤ p := by exact_mod_cast hFp
    have hTerm : ratioGap R' / (p : ℚ) ≤ ratioGap R / (F : ℚ) :=
      (div_le_div_of_nonneg_left hGap' hFq hFpq).trans
        (div_le_div_of_nonneg_right hMon hFq.le)
    have hTail : (xs.length : ℚ) * (ratioGap R' / (F : ℚ)) ≤
        (xs.length : ℚ) * (ratioGap R / (F : ℚ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMon hFq.le) (by positivity)
    change ratioGap (xs.foldl extendProducts R') + (1 / (p : ℚ) + reciprocalSum xs) ≤ ratioGap R ∧
      ratioGap R ≤ ratioGap (xs.foldl extendProducts R') +
        (1 / (p : ℚ) + reciprocalSum xs) + ((xs.length + 1 : ℕ) : ℚ) * (ratioGap R / (F : ℚ))
    push_cast
    constructor
    · linarith
    · linarith

private theorem quotient_bounds (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ((n / p : ℕ) : ℚ) ≤ (n : ℚ) / (p : ℚ) ∧
      (n : ℚ) / (p : ℚ) < ((n / p : ℕ) : ℚ) + 1 := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  constructor
  · apply (le_div_iff₀ hpQ).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp (le_refl (n / p))
  · apply (div_lt_iff₀ hpQ).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n / p))

private theorem score_sum_bounds {S : ℕ} {xs : List ℕ} (h : ∀ p ∈ xs, 0 < p) :
    (scoreSum S xs : ℚ) ≤ (S : ℚ) * reciprocalSum xs ∧
      (S : ℚ) * reciprocalSum xs ≤ (scoreSum S xs : ℚ) + (xs.length : ℚ) := by
  induction xs with
  | nil => simp [scoreSum, reciprocalSum]
  | cons p xs ih =>
    obtain ⟨hL,hU⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨hPL,hPU⟩ := quotient_bounds S (h p List.mem_cons_self)
    rw [show scoreSum S (p :: xs) = floorScore S p + scoreSum S xs by simp [scoreSum]]
    rw [show reciprocalSum (p :: xs) = 1 / (p : ℚ) + reciprocalSum xs by simp [reciprocalSum]]
    simp only [floorScore, List.length_cons, mul_add, mul_one_div, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

private theorem core_budget_bounds {S : ℕ} {R : ℕ × ℕ} (hA : 0 < R.1) (hG : 0 ≤ ratioGap R) :
    (coreBudget S R : ℚ) ≤ (S : ℚ) * ratioGap R ∧
      (S : ℚ) * ratioGap R < (coreBudget S R : ℚ) + 1 := by
  have hAq : (0 : ℚ) < R.1 := by exact_mod_cast hA
  have hG' : 0 ≤ 2 * (R.2 : ℚ) - (R.1 : ℚ) := by
    unfold ratioGap at hG
    simpa only [zero_mul] using (le_div_iff₀ hAq).mp hG
  have hN : R.1 ≤ 2 * R.2 := by exact_mod_cast (sub_nonneg.mp hG')
  have hQ := quotient_bounds (S * (2 * R.2 - R.1)) hA
  simpa only [coreBudget, ratioGap, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_ofNat, mul_div_assoc] using hQ

/-- A small positive final gap forces the sum of the rounded reciprocals
within the list length plus one below the rounded initial gap. -/
theorem critical_score_band {S F : ℕ} {R : ℕ × ℕ} {xs : List ℕ}
    (hA : 0 < R.1) (hF : 0 < F) (hFloors : ∀ p ∈ xs, F ≤ p)
    (hFinal : 0 ≤ ratioGap (xs.foldl extendProducts R))
    (hCritical : (S : ℚ) * ratioGap (xs.foldl extendProducts R) ≤ 1)
    (hError : (S : ℚ) * ((xs.length : ℚ) * (ratioGap R / (F : ℚ))) < 1) :
    scoreSum S xs ≤ coreBudget S R ∧
      coreBudget S R ≤ scoreSum S xs + xs.length + 1 := by
  obtain ⟨hGapLo,hGapHi⟩ := gap_sum_bounds hA hF hFloors hFinal
  have hG : 0 ≤ ratioGap R := by linarith [reciprocalSum_nonneg xs]
  obtain ⟨hBL,hBU⟩ := core_budget_bounds (S := S) hA hG
  obtain ⟨hSumLo,hSumHi⟩ := score_sum_bounds (S := S) (fun p hp => hF.trans_le (hFloors p hp))
  have hS : (0 : ℚ) ≤ S := by positivity
  have hFinalNonneg := mul_nonneg hS hFinal
  have hL := mul_le_mul_of_nonneg_left hGapLo hS
  have hU := mul_le_mul_of_nonneg_left hGapHi hS
  simp only [mul_add] at hL hU
  constructor
  · have hLt : (scoreSum S xs : ℚ) < (coreBudget S R : ℚ) + 1 := by linarith
    have hNat : scoreSum S xs < coreBudget S R + 1 := by exact_mod_cast hLt
    omega
  · have hLt : (coreBudget S R : ℚ) < (scoreSum S xs : ℚ) + (xs.length : ℚ) + 2 := by linarith
    have hNat : coreBudget S R < scoreSum S xs + xs.length + 2 := by exact_mod_cast hLt
    omega

/-- The indexed catalog holds values shifted up by one so the closed
residue interval can be checked using the existing open-left gap test. -/
def residueGapOK (tree : CoreTree) (budget spent error : ℕ) : Bool :=
  if spent ≤ budget then
    coreGapOK tree (budget - spent - error) (budget - spent + 1)
  else true

/-- The check can use a single score or a precomputed sum of two scores
as its final catalog entry. -/
theorem residue_gap_excludes {tree : CoreTree} {a b budget spent error score : ℕ}
    (hValid : tree.valid a b = true)
    (hCheck : residueGapOK tree budget spent error = true)
    (hMem : score + 1 ∈ tree.toList)
    (hLower : spent + score ≤ budget) : spent + score + error < budget := by
  have hSpent : spent ≤ budget := by omega
  have hGap : coreGapOK tree (budget - spent - error) (budget - spent + 1) = true := by
    simpa only [residueGapOK, if_pos hSpent] using hCheck
  by_contra! hUpper
  have hLo : budget - spent - error < score + 1 := by omega
  have hHi := core_gap_excludes hValid hGap hMem hLo
  omega

/-- A transformed catalog is accepted only after it covers the rounded
value of every entry in the original catalog. -/
def scoreCatalogCovers (scale : ℕ) (catalog scores : CoreTree) : Bool :=
  catalog.toList.all fun w => scores.contains (floorScore scale w + 1)

theorem score_mem_of_cover {scale : ℕ} {catalog scores : CoreTree} {w : ℕ}
    (hCover : scoreCatalogCovers scale catalog scores = true) (hw : w ∈ catalog.toList) :
    floorScore scale w + 1 ∈ scores.toList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp hCover w hw)

/-- A pair-sum tree covers every cross-sum, irrespective of the order and
support restrictions on the original entries. -/
def pairScoreCatalogCovers (scale : ℕ) (seventh eighth pairs : CoreTree) : Bool :=
  let first := seventh.toList.map (floorScore scale)
  let second := eighth.toList.map (floorScore scale)
  first.all fun v => second.all fun w => pairs.contains (v + w + 1)

theorem pair_mem_of_cover {scale : ℕ} {seventh eighth pairs : CoreTree} {v w : ℕ}
    (hCover : pairScoreCatalogCovers scale seventh eighth pairs = true)
    (hv : v ∈ seventh.toList) (hw : w ∈ eighth.toList) :
    floorScore scale v + floorScore scale w + 1 ∈ pairs.toList := by
  have hV : floorScore scale v ∈ seventh.toList.map (floorScore scale) :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  have hW : floorScore scale w ∈ eighth.toList.map (floorScore scale) :=
    List.mem_map.mpr ⟨w,hw,rfl⟩
  exact CoreTree.mem_of_contains (List.all_eq_true.mp (List.all_eq_true.mp hCover _ hV) _ hW)

/-- The eight exterior terms have a residue band of width nine at scale 10^37. -/
theorem eighth_critical_score_band {R : ℕ × ℕ} {xs : List ℕ}
    (hA : 0 < R.1) (hLen : xs.length = 8) (hFloors : ∀ p ∈ xs, 41 * 10 ^ 18 ≤ p)
    (hStart : ratioGap R ≤ 1 / (10 ^ 19 : ℚ))
    (hFinal : 0 ≤ ratioGap (xs.foldl extendProducts R))
    (hCritical : (10 ^ 37 : ℚ) * ratioGap (xs.foldl extendProducts R) ≤ 1) :
    scoreSum (10 ^ 37) xs ≤ coreBudget (10 ^ 37) R ∧
      coreBudget (10 ^ 37) R ≤ scoreSum (10 ^ 37) xs + 9 := by
  have hErr : ((10 ^ 37 : ℕ) : ℚ) *
      ((xs.length : ℚ) * (ratioGap R / ((41 * 10 ^ 18 : ℕ) : ℚ))) < 1 := by
    rw [hLen]
    push_cast
    have hDiv := div_le_div_of_nonneg_right hStart (by positivity : (0 : ℚ) ≤ 41 * 10 ^ 18)
    have hBound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hDiv (by norm_num : (0 : ℚ) ≤ 8))
      (by positivity : (0 : ℚ) ≤ 10 ^ 37)
    have hNum : (10 ^ 37 : ℚ) * (8 * (1 / 10 ^ 19 / (41 * 10 ^ 18))) < 1 := by norm_num
    have hResult := hBound.trans_lt hNum
    norm_num at hResult ⊢
    exact hResult
  have h := critical_score_band hA (by decide : 0 < (41 * 10 ^ 18 : ℕ)) hFloors hFinal
    (by push_cast; exact hCritical) hErr
  rw [hLen] at h
  exact ⟨h.1, h.2.trans_eq (by omega)⟩


/-- A positive entry in a critical window yields the gap bounds required by
the integer score certificate. -/
theorem critical_extension_gap {R : ℕ × ℕ} {k w : ℕ}
    (hA : 0 < R.1) (hw : 0 < w)
    (hLo : R.1 / (2 * R.2 - R.1) < w)
    (hHi : w ≤ ((k + 2) * R.1) / (2 * (k + 1) * R.2 - (k + 2) * R.1)) :
    0 ≤ ratioGap (extendProducts R w) ∧
      (k : ℚ) * ratioGap (extendProducts R w) ≤ 1 := by
  let N := (k + 2) * R.1
  let D := 2 * (k + 1) * R.2
  let T := extendProducts R w
  change w ≤ N / (D - N) at hHi
  have hPos : 0 < D - N := by
    by_contra! hn
    have hZero : D - N = 0 := by omega
    rw [hZero, Nat.div_zero] at hHi
    omega
  have hND : N < D := Nat.sub_pos_iff_lt.mp hPos
  have hScale : (k + 1) * R.1 < (k + 1) * (2 * R.2) := by
    rw [show (k + 1) * (2 * R.2) = D by unfold D; ring]
    exact (Nat.mul_le_mul_right R.1 (by omega : k + 1 ≤ k + 2)).trans_lt hND
  have hProper := Nat.lt_of_mul_lt_mul_left hScale
  have hPre := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hProper)).mp hLo
  have hPost := (Nat.le_div_iff_mul_le hPos).mp hHi
  have hProperT : T.1 < 2 * T.2 := by
    have hSplit : w * (2 * R.2 - R.1) + w * R.1 = w * (2 * R.2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hProper.le]
    have hv : R.1 + w * R.1 < w * (2 * R.2) := by omega
    simpa only [T, extendProducts, Nat.mul_add, Nat.mul_one, mul_assoc, mul_comm, mul_left_comm,
      add_comm] using hv
  have hNearT : 2 * (k + 1) * T.2 ≤ (k + 2) * T.1 := by
    have hSplit : w * (D - N) + w * N = w * D := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hND.le]
    have hv : w * D ≤ w * N + N := by omega
    calc
      2 * (k + 1) * T.2 = w * D := by unfold T D extendProducts; ring
      _ ≤ w * N + N := hv
      _ = (k + 2) * T.1 := by unfold T N extendProducts; ring
  have hAQ : (0 : ℚ) < T.1 := by
    exact_mod_cast (Nat.mul_pos hA (Nat.succ_pos w) : 0 < T.1)
  have hPQ : (T.1 : ℚ) < 2 * (T.2 : ℚ) := by exact_mod_cast hProperT
  have hNearQ : 2 * ((k : ℚ) + 1) * (T.2 : ℚ) ≤ ((k : ℚ) + 2) * (T.1 : ℚ) := by
    exact_mod_cast hNearT
  change 0 ≤ ratioGap T ∧ (k : ℚ) * ratioGap T ≤ 1
  unfold ratioGap
  refine ⟨div_nonneg (sub_nonneg.mpr hPQ.le) hAQ.le, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hAQ, one_mul]
  have hM : ((k : ℚ) + 1) * (2 * (T.2 : ℚ) - (T.1 : ℚ)) ≤ (T.1 : ℚ) := by
    nlinarith only [hNearQ]
  exact (mul_le_mul_of_nonneg_right (by linarith : (k : ℚ) ≤ (k : ℚ) + 1)
    (sub_nonneg.mpr hPQ.le)).trans hM

/-- A rectangle is rejected by one lookup if its entire feasible range
of residuals is absent from the shifted residue catalog. -/
def rectangleGapOK (residues : CoreTree) (vLo vHi wLo wHi error : ℕ) : Bool :=
  coreGapOK residues (vLo + wLo) (vHi + wHi + error + 1)

theorem rectangle_gap_excludes
    {residues : CoreTree} {a b vLo vHi wLo wHi v w target error : ℕ}
    (hValid : residues.valid a b = true)
    (hCheck : rectangleGapOK residues vLo vHi wLo wHi error = true)
    (hV : vLo ≤ v ∧ v ≤ vHi) (hW : wLo ≤ w ∧ w ≤ wHi)
    (hTarget : target + 1 ∈ residues.toList) (hLower : v + w ≤ target) :
    v + w + error < target := by
  have hGap := core_gap_excludes hValid hCheck hTarget (by omega)
  omega


end OMA.Erdos1052Z11EighthReciprocal

#print axioms OMA.Erdos1052Z11EighthReciprocal.critical_score_band
#print axioms OMA.Erdos1052Z11EighthReciprocal.residue_gap_excludes
#print axioms OMA.Erdos1052Z11EighthReciprocal.pair_mem_of_cover
#print axioms OMA.Erdos1052Z11EighthReciprocal.eighth_critical_score_band
#print axioms OMA.Erdos1052Z11EighthReciprocal.critical_extension_gap
#print axioms OMA.Erdos1052Z11EighthReciprocal.rectangle_gap_excludes
