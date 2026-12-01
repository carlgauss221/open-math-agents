import Erdos1052Z11NearFourPairLinkMultipliersChecks
import Erdos1052Z11FarSmallBinaryCoreMultipliers
import Erdos1052Z11NearNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open private free free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 6000

def NearLinkFactors (b : ℕ) (F : Finset ℕ) : Prop :=
  ∀ p ∈ F, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)

private theorem partner_cases {b : ℕ} (hb : b ∈ partners) :
    b = 57541523965341613 ∨ b = 57541523968855453 := by
  simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb

private theorem earlier_values_exact :
    [25364273089539473407, 40509232342592651263] ++ nearNinePrimeList.filter (fun p => p < 1191 * 10 ^ 27) =
      nearLinkEarlierValues := by
  decide +kernel

private theorem parent_mem {p : ℕ} (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27) :
    p ∈ nearLinkEarlierValues := by
  rw [← earlier_values_exact]
  apply List.mem_append.mpr
  rcases hp with hp | ⟨hp, hCap⟩
  · left
    simpa only [closePrimes, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hp
  · exact Or.inr (List.mem_filter.mpr ⟨hp, decide_eq_true hCap⟩)

private theorem earlier_floor_checked :
    nearLinkEarlierValues.all (fun d => decide (nearLinkEarlierFloor ≤ d)) = true := by
  decide +kernel

private theorem earlier_floor {p : ℕ} (hp : p ∈ nearLinkEarlierValues) : nearLinkEarlierFloor ≤ p :=
  of_decide_eq_true (List.all_eq_true.mp earlier_floor_checked p hp)

theorem near_link_product_pos {b : ℕ} {F : Finset ℕ} (hb : b ∈ partners) (hF : NearLinkFactors b F) :
    0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => by
  rcases hF p hp with hp | hp
  · exact (by decide : 0 < 907039141).trans_le (free_lower b hb p hp)
  · exact (by decide : 0 < nearLinkEarlierFloor).trans_le (earlier_floor (parent_mem hp))

private theorem r_core_parts_eq {b : ℕ} (hb : b ∈ partners) :
    (farSmallBinaryCoreMultiplierList b).filter (fun d => d ≤ nearLinkRCap) = nearLinkRCoreParts b := by
  rcases partner_cases hb with rfl | rfl <;> decide +kernel

private theorem x_core_parts_eq {b : ℕ} (hb : b ∈ partners) :
    (farSmallBinaryCoreMultiplierList b).filter (fun d => d ≤ nearLinkXCap) = nearLinkXCoreParts b := by
  rcases partner_cases hb with rfl | rfl <;> decide +kernel

private theorem near_link_product_mem {b cap : ℕ} {F : Finset ℕ} {core : List ℕ}
    (hb : b ∈ partners) (hF : NearLinkFactors b F) (hBound : (∏ p ∈ F, p) ≤ cap)
    (hCap : cap ≤ nearLinkRCap)
    (hCore : (farSmallBinaryCoreMultiplierList b).filter (fun d => d ≤ cap) = core) :
    (∏ p ∈ F, p) ∈ nearLinkProducts cap core := by
  let D := F ∩ nearLinkEarlierValues.toFinset
  let R := F \ nearLinkEarlierValues.toFinset
  let d := ∏ p ∈ D, p
  let c := ∏ p ∈ R, p
  have hSplit : d * c = ∏ p ∈ F, p := Finset.prod_inter_mul_prod_sdiff F _ _
  have hDCap : d * c ≤ cap := hSplit.symm ▸ hBound
  have hDPos : 0 < d := near_link_product_pos hb fun p hp => hF p (Finset.mem_inter.mp hp).1
  have hRPos : 0 < c := near_link_product_pos hb fun p hp => hF p (Finset.mem_sdiff.mp hp).1
  have hDLe : d ≤ cap := (Nat.le_mul_of_pos_right d hRPos).trans hDCap
  have hRLe : c ≤ cap := (Nat.le_mul_of_pos_left c hDPos).trans hDCap
  have hDLo : nearLinkEarlierFloor ^ D.card ≤ d := by
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' fun p hp => earlier_floor (List.mem_toFinset.mp (Finset.mem_inter.mp hp).2)
  have hDCard : D.card ≤ 1 := by
    by_contra! hLarge
    have hLo : nearLinkEarlierFloor ^ 2 ≤ d :=
      (Nat.pow_le_pow_right (by decide : 0 < nearLinkEarlierFloor) (show 2 ≤ D.card by omega)).trans hDLo
    exact (by decide +kernel : ¬ nearLinkEarlierFloor ^ 2 ≤ nearLinkRCap) (hLo.trans (hDLe.trans hCap))
  have hRFree : R ⊆ free b := fun p hp => (hF p (Finset.mem_sdiff.mp hp).1).resolve_right
    (fun hEarly => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr (parent_mem hEarly)))
  have hRFloor : 907039141 ^ R.card ≤ c := by
    rw [← Finset.prod_const (s := R)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hRFree hp)
  have hRCard : R.card ≤ 4 := by
    by_contra! hLarge
    have hLo : 907039141 ^ 5 ≤ c :=
      (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 5 ≤ R.card by omega)).trans hRFloor
    exact (by decide +kernel : ¬ 907039141 ^ 5 ≤ nearLinkRCap) (hLo.trans (hRLe.trans hCap))
  have hCoreMem : c ∈ core := by
    rw [← hCore]
    have hRCap : 2 * c ≤ 10 ^ 45 :=
      (Nat.mul_le_mul_left 2 (hRLe.trans hCap)).trans (by decide +kernel)
    exact List.mem_filter.mpr ⟨far_small_binary_core_multiplier_mem hb hRFree hRCard hRCap,
      decide_eq_true hRLe⟩
  rw [← hSplit]
  unfold nearLinkProducts
  apply List.mem_append.mpr
  by_cases hEmpty : D = ∅
  · left
    simpa only [d, hEmpty, Finset.prod_empty, Nat.one_mul] using hCoreMem
  · right
    have hOne : D.card = 1 := by
      have hPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      omega
    obtain ⟨p, hSingle⟩ := Finset.card_eq_one.mp hOne
    have hpD : p ∈ D := hSingle.symm ▸ Finset.mem_singleton_self p
    have hpEarly := List.mem_toFinset.mp (Finset.mem_inter.mp hpD).2
    have hd : d = p := by simp only [d, hSingle, Finset.prod_singleton]
    have hpCap : p * c ≤ cap := hd ▸ hDCap
    have hCoreShort : c ≤ cap / nearLinkEarlierFloor := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < nearLinkEarlierFloor)).mpr
      rw [Nat.mul_comm c]
      exact (Nat.mul_le_mul_right c (earlier_floor hpEarly)).trans hpCap
    rw [hd]
    apply List.mem_flatMap.mpr
    refine ⟨p, hpEarly, List.mem_filterMap.mpr ⟨c, ?_, ?_⟩⟩
    · exact List.mem_filter.mpr ⟨hCoreMem, decide_eq_true hCoreShort⟩
    · simp only [if_pos hpCap]

private theorem check_power {cap jMax j M : ℕ} {test : ℕ → Bool}
    (hc : nearLinkCheckPowers cap jMax test M = true) (hj : j ≤ jMax) (hCap : 11 ^ j * M ≤ cap) :
    test (11 ^ j * M) = true := by
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  simpa only [if_pos hCap] using h

/-- Every admissible predecessor odd part belongs to the checked tree. -/
theorem near_link_r_part_checked {b k : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : NearLinkFactors b F) (hCap : 11 ^ k * (∏ p ∈ F, p) ≤ nearLinkRCap) :
    (nearLinkParts b).contains (11 ^ k * (∏ p ∈ F, p)) = true := by
  let M := ∏ p ∈ F, p
  have hPos := near_link_product_pos hb hF
  have hProd : M ≤ nearLinkRCap := (Nat.le_mul_of_pos_left M (by positivity : 0 < (11 : ℕ) ^ k)).trans hCap
  have hm := near_link_product_mem hb hF hProd le_rfl (r_core_parts_eq hb)
  have hCheck : nearLinkRCheck b = true := by
    rcases partner_cases hb with rfl | rfl
    · exact first_r_checked
    · exact second_r_checked
  have hk : k ≤ 28 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 29 ≤ 11 ^ k * M :=
      (Nat.pow_le_pow_right (by decide) (show 29 ≤ k by omega)).trans (Nat.le_mul_of_pos_right _ hPos)
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 29 ≤ nearLinkRCap) (hPow.trans hCap)
  exact check_power (List.all_eq_true.mp hCheck M hm) hk hCap

/-- For each seed order, every admissible destination multiplier is in the
corresponding residue bucket. -/
theorem near_link_x_part_checked {b j : ℕ} {H : Finset ℕ} {row : NearLinkRow}
    (hb : b ∈ partners) (hH : NearLinkFactors b H) (hRow : row ∈ nearLinkRows b)
    (hCap : 11 ^ j * (∏ p ∈ H, p) ≤ nearLinkXCap) :
    row.coversMultiplier (11 ^ j * (∏ p ∈ H, p)) = true := by
  let M := ∏ p ∈ H, p
  have hPos := near_link_product_pos hb hH
  have hProd : M ≤ nearLinkXCap := (Nat.le_mul_of_pos_left M (by positivity : 0 < (11 : ℕ) ^ j)).trans hCap
  have hm := near_link_product_mem hb hH hProd (by decide +kernel : nearLinkXCap ≤ nearLinkRCap) (x_core_parts_eq hb)
  have hCheck : nearLinkXCheck b = true := by
    rcases partner_cases hb with rfl | rfl
    · exact first_x_checked
    · exact second_x_checked
  have hj : j ≤ 23 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 24 ≤ 11 ^ j * M :=
      (Nat.pow_le_pow_right (by decide) (show 24 ≤ j by omega)).trans (Nat.le_mul_of_pos_right _ hPos)
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 24 ≤ nearLinkXCap) (hPow.trans hCap)
  exact List.all_eq_true.mp (check_power (List.all_eq_true.mp hCheck M hm) hj hCap) row hRow

/-- The four classified seed indices each have a residue row. -/
theorem near_link_row_of_index {b base t : ℕ} (hb : b ∈ partners)
    (hIdx : (base, t) ∈ nearFourPairLinkIndices) :
    ∃ row ∈ nearLinkRows b, row.base = base ∧ row.index = t := by
  have hRows : (nearLinkRows b).map (fun row => (row.base, row.index)) = nearFourPairLinkIndices := by
    rcases partner_cases hb with rfl | rfl
    · exact first_seed_rows
    · exact second_seed_rows
  rw [← hRows] at hIdx
  obtain ⟨row, hRow, hEq⟩ := List.mem_map.mp hIdx
  exact ⟨row, hRow, Prod.mk.inj hEq⟩

#print axioms near_link_r_part_checked
#print axioms near_link_x_part_checked
#print axioms near_link_row_of_index

end OMA.Erdos1052Z11NearFourPairLinkChecks
