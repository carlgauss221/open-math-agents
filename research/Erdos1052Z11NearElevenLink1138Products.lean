import Erdos1052Z11NearFourPairLinkCoverage
import Erdos1052Z11NearElevenLink1138DestinationTrees
import Mathlib.Data.List.Chain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenLink1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks
  (NearLinkParts NearLinkFactors nearLinkEarlierValues nearLinkEarlierFloor nearLinkXCap
    nearLinkXCoreParts nearLinkProducts nearLinkCheckPowers near_link_product_pos)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open private free free_lower from Erdos1052Z11Core45FarSieveData
open private parent_mem earlier_floor near_link_product_mem x_core_parts_eq check_power
  from Erdos1052Z11NearFourPairLinkCoverage

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 512

def elevenRCoreParts (b : ℕ) : List ℕ :=
  (farSmallBinaryCoreMultiplierList b).filter (fun d => d ≤ nearElevenRCap)

def elevenRSingleProducts (b p : ℕ) : List ℕ :=
  let small := (elevenRCoreParts b).filter (fun m => m ≤ nearElevenRCap / nearLinkEarlierFloor)
  small.filterMap fun m => if p * m ≤ nearElevenRCap then some (p * m) else none

def elevenRShortEarlier : List ℕ :=
  nearLinkEarlierValues.filter (fun p => p ≤ nearElevenRCap / nearLinkEarlierFloor)

def elevenRDoubleProducts (p : ℕ) : List ℕ :=
  elevenRShortEarlier.filterMap fun q =>
    if p < q ∧ p * q ≤ nearElevenRCap then some (p * q) else none

private theorem near_eleven_r_product_family {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : NearLinkFactors b F) (hBound : (∏ p ∈ F, p) ≤ nearElevenRCap) :
    (∏ p ∈ F, p) ∈ elevenRCoreParts b ∨
      (∃ d ∈ nearLinkEarlierValues, (∏ p ∈ F, p) ∈ elevenRSingleProducts b d) ∨
      ∃ d ∈ elevenRShortEarlier, (∏ p ∈ F, p) ∈ elevenRDoubleProducts d := by
  let D := F ∩ nearLinkEarlierValues.toFinset
  let R := F \ nearLinkEarlierValues.toFinset
  let d := ∏ p ∈ D, p
  let c := ∏ p ∈ R, p
  have hSplit : d * c = ∏ p ∈ F, p := Finset.prod_inter_mul_prod_sdiff F _ _
  have hDCap : d * c ≤ nearElevenRCap := hSplit.symm ▸ hBound
  have hDPos : 0 < d := near_link_product_pos hb fun p hp => hF p (Finset.mem_inter.mp hp).1
  have hRPos : 0 < c := near_link_product_pos hb fun p hp => hF p (Finset.mem_sdiff.mp hp).1
  have hDLe : d ≤ nearElevenRCap := (Nat.le_mul_of_pos_right d hRPos).trans hDCap
  have hRLe : c ≤ nearElevenRCap := (Nat.le_mul_of_pos_left c hDPos).trans hDCap
  have hDLo : nearLinkEarlierFloor ^ D.card ≤ d := by
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' fun p hp => earlier_floor (List.mem_toFinset.mp (Finset.mem_inter.mp hp).2)
  have hDCard : D.card ≤ 2 := by
    by_contra! hLarge
    have hLo : nearLinkEarlierFloor ^ 3 ≤ d :=
      (Nat.pow_le_pow_right (by decide : 0 < nearLinkEarlierFloor) hLarge).trans hDLo
    exact (by decide +kernel : ¬ nearLinkEarlierFloor ^ 3 ≤ nearElevenRCap) (hLo.trans hDLe)
  have hRFree : R ⊆ free b := fun p hp => (hF p (Finset.mem_sdiff.mp hp).1).resolve_right
    (fun hEarly => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr (parent_mem hEarly)))
  have hRFloor : 907039141 ^ R.card ≤ c := by
    rw [← Finset.prod_const (s := R)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hRFree hp)
  have hRCard : R.card ≤ 4 := by
    by_contra! hLarge
    have hLo : 907039141 ^ 5 ≤ c :=
      (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hLarge).trans hRFloor
    exact (by decide +kernel : ¬ 907039141 ^ 5 ≤ nearElevenRCap) (hLo.trans hRLe)
  have hCoreMem : c ∈ elevenRCoreParts b := by
    have hRCap : 2 * c ≤ 10 ^ 45 :=
      (Nat.mul_le_mul_left 2 hRLe).trans (by decide +kernel)
    exact List.mem_filter.mpr ⟨far_small_binary_core_multiplier_mem hb hRFree hRCard hRCap,
      decide_eq_true hRLe⟩
  have hEarlyOfD (p : ℕ) (hp : p ∈ D) : p ∈ nearLinkEarlierValues :=
    List.mem_toFinset.mp (Finset.mem_inter.mp hp).2
  have hCases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rw [← hSplit]
  rcases hCases with hEmpty | hOne | hTwo
  · left
    simpa only [d, Finset.card_eq_zero.mp hEmpty, Finset.prod_empty, Nat.one_mul] using hCoreMem
  · right; left
    obtain ⟨p, hSingle⟩ := Finset.card_eq_one.mp hOne
    have hpEarly := hEarlyOfD p (hSingle.symm ▸ Finset.mem_singleton_self p)
    have hd : d = p := by simp only [d, hSingle, Finset.prod_singleton]
    have hpCap : p * c ≤ nearElevenRCap := hd ▸ hDCap
    have hCoreShort : c ≤ nearElevenRCap / nearLinkEarlierFloor := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < nearLinkEarlierFloor)).mpr
      rw [Nat.mul_comm c]
      exact (Nat.mul_le_mul_right c (earlier_floor hpEarly)).trans hpCap
    refine ⟨p, hpEarly, ?_⟩
    rw [hd]
    exact List.mem_filterMap.mpr ⟨c, List.mem_filter.mpr ⟨hCoreMem, decide_eq_true hCoreShort⟩,
      if_pos hpCap⟩
  · right; right
    have hRZero : R.card = 0 := by
      by_contra! hn
      have hFree : 907039141 ≤ c :=
        (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 1 ≤ R.card by omega)).trans hRFloor
      have hLow : nearLinkEarlierFloor ^ 2 * 907039141 ≤ d * c :=
        Nat.mul_le_mul (hTwo ▸ hDLo) hFree
      exact (by decide +kernel : ¬ nearLinkEarlierFloor ^ 2 * 907039141 ≤ nearElevenRCap)
        (hLow.trans hDCap)
    have hc : c = 1 := by simp only [c, Finset.card_eq_zero.mp hRZero, Finset.prod_empty]
    rw [hc, Nat.mul_one]
    obtain ⟨p, q, hNe, hPair⟩ := Finset.card_eq_two.mp hTwo
    have hOrder : ∃ x y, x < y ∧ D = {x,y} := by
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · exact ⟨p, q, hLt, hPair⟩
      · exact ⟨q, p, hGt, hPair.trans (Finset.pair_comm p q)⟩
    obtain ⟨x, y, hLt, hPair'⟩ := hOrder
    have hX := hEarlyOfD x (hPair'.symm ▸ Finset.mem_insert_self x ({y} : Finset ℕ))
    have hY := hEarlyOfD y (hPair'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hd : d = x * y := by simp only [d, hPair', Finset.prod_pair hLt.ne]
    have hCap : x * y ≤ nearElevenRCap := hd ▸ hDLe
    have hFitX : x ≤ nearElevenRCap / nearLinkEarlierFloor :=
      (Nat.le_div_iff_mul_le (by decide : 0 < nearLinkEarlierFloor)).mpr
        ((Nat.mul_le_mul_left x (earlier_floor hY)).trans hCap)
    have hFitY : y ≤ nearElevenRCap / nearLinkEarlierFloor := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < nearLinkEarlierFloor)).mpr
      rw [Nat.mul_comm y]
      exact (Nat.mul_le_mul_right y (earlier_floor hX)).trans hCap
    refine ⟨x, List.mem_filter.mpr ⟨hX, decide_eq_true hFitX⟩, ?_⟩
    rw [hd]
    exact List.mem_filterMap.mpr ⟨y, List.mem_filter.mpr ⟨hY, decide_eq_true hFitY⟩,
      if_pos ⟨hLt, hCap⟩⟩

/-- The predecessor cover is evaluated separately for zero, one, and two
previous exterior factors. -/
def elevenRCoreCheck (b : ℕ) (test : ℕ → Bool) : Bool :=
  (elevenRCoreParts b).all (nearLinkCheckPowers nearElevenRCap 42 test)

def elevenRSingleCheck (b : ℕ) (test : ℕ → Bool) (p : ℕ) : Bool :=
  (elevenRSingleProducts b p).all (nearLinkCheckPowers nearElevenRCap 42 test)

def elevenRDoubleCheck (test : ℕ → Bool) (p : ℕ) : Bool :=
  (elevenRDoubleProducts p).all (nearLinkCheckPowers nearElevenRCap 42 test)

theorem eleven_r_odd_part_of_checked {b k : ℕ} {F : Finset ℕ} {test : ℕ → Bool}
    (hb : b ∈ partners) (hF : NearLinkFactors b F)
    (hBound : 11 ^ k * (∏ p ∈ F, p) ≤ nearElevenRCap)
    (hCore : elevenRCoreCheck b test = true)
    (hSingle : nearLinkEarlierValues.all (elevenRSingleCheck b test) = true)
    (hDouble : elevenRShortEarlier.all (elevenRDoubleCheck test) = true) :
    test (11 ^ k * (∏ p ∈ F, p)) = true := by
  let M := ∏ p ∈ F, p
  have hPos := near_link_product_pos hb hF
  have hProd : M ≤ nearElevenRCap := (Nat.le_mul_of_pos_left M (by positivity : 0 < (11 : ℕ) ^ k)).trans hBound
  have hPowers : nearLinkCheckPowers nearElevenRCap 42 test M = true := by
    rcases near_eleven_r_product_family hb hF hProd with hM | ⟨p,hp,hM⟩ | ⟨p,hp,hM⟩
    · exact List.all_eq_true.mp hCore M hM
    · exact List.all_eq_true.mp (List.all_eq_true.mp hSingle p hp) M hM
    · exact List.all_eq_true.mp (List.all_eq_true.mp hDouble p hp) M hM
  have hk : k ≤ 42 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 43 ≤ 11 ^ k * M :=
      (Nat.pow_le_pow_right (by decide) hLarge).trans (Nat.le_mul_of_pos_right _ hPos)
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 43 ≤ nearElevenRCap) (hPow.trans hBound)
  exact check_power hPowers hk hBound

private theorem eleven_part_mem_of_contains {d : ℕ} {tree : NearLinkParts}
    (h : tree.contains d = true) : d ∈ elevenPartsValues tree := by
  induction tree with
  | leaf xs => exact List.contains_iff_mem.mp h
  | branch cut left right ihLeft ihRight =>
    by_cases hLt : d < cut
    · exact List.mem_append_left _ (ihLeft (by simpa only [NearLinkParts.contains, if_pos hLt] using h))
    · exact List.mem_append_right _ (ihRight (by simpa only [NearLinkParts.contains, if_neg hLt] using h))

private theorem eleven_parts_rows_eq {b : ℕ} (hb : b ∈ partners) :
    elevenPartsValues (elevenXParts b) = (elevenCoefficients b).map Prod.fst := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem eleven_coefficient_inverse {b : ℕ} (hb : b ∈ partners) :
    (elevenCoefficients b).all (fun row => decide ((row.1 * row.2) % 569 = 1)) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

/-- Admissible destination products lie in the coefficient tree when they
are invertible modulo 569. -/
def elevenXCheck (b : ℕ) : Bool :=
  (nearLinkProducts nearLinkXCap (nearLinkXCoreParts b)).all
    (nearLinkCheckPowers nearLinkXCap 23 (fun c =>
      if c % 569 = 0 then true else (elevenXParts b).contains c))

theorem eleven_x_coefficient_of_check {b j : ℕ} {H : Finset ℕ}
    (hb : b ∈ partners) (hH : NearLinkFactors b H)
    (hCap : 11 ^ j * (∏ p ∈ H, p) ≤ nearLinkXCap)
    (hC0 : (11 ^ j * (∏ p ∈ H, p)) % 569 ≠ 0)
    (hCheck : elevenXCheck b = true) :
    ∃ ci : ℕ, (11 ^ j * (∏ p ∈ H, p), ci) ∈ elevenCoefficients b ∧
      ((11 ^ j * (∏ p ∈ H, p)) * ci) % 569 = 1 := by
  let M := ∏ p ∈ H, p
  let c := 11 ^ j * M
  have hPos := near_link_product_pos hb hH
  have hProd : M ≤ nearLinkXCap := (Nat.le_mul_of_pos_left M (by positivity : 0 < (11 : ℕ) ^ j)).trans hCap
  have hm := near_link_product_mem hb hH hProd (by decide +kernel) (x_core_parts_eq hb)
  have hj : j ≤ 23 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 24 ≤ 11 ^ j * M :=
      (Nat.pow_le_pow_right (by decide) hLarge).trans (Nat.le_mul_of_pos_right _ hPos)
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 24 ≤ nearLinkXCap) (hPow.trans hCap)
  have hTest := check_power (List.all_eq_true.mp hCheck M hm) hj hCap
  change (if c % 569 = 0 then true else (elevenXParts b).contains c) = true at hTest
  rw [if_neg hC0] at hTest
  have hMem := eleven_part_mem_of_contains hTest
  rw [eleven_parts_rows_eq hb] at hMem
  obtain ⟨⟨d, ci⟩, hRow, hEq⟩ := List.mem_map.mp hMem
  change d = c at hEq
  have hInv := of_decide_eq_true (List.all_eq_true.mp (eleven_coefficient_inverse hb) (d,ci) hRow)
  rw [hEq] at hRow hInv
  exact ⟨ci, hRow, hInv⟩

theorem eleven_coefficients_ordered {b : ℕ} (hb : b ∈ partners) :
    (elevenCoefficients b).Pairwise (fun p q => p.1 ≤ q.1) := by
  have : IsTrans (ℕ × ℕ) (fun p q => p.1 ≤ q.1) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  apply List.isChain_iff_pairwise.mp
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

#print axioms eleven_r_odd_part_of_checked
#print axioms eleven_x_coefficient_of_check
#print axioms eleven_coefficients_ordered

end OMA.Erdos1052Z11NearElevenLink1138
