import Erdos1052Z11NearPrefixRankData488
import Erdos1052Z11NearSixCatalogData
import Erdos1052Z11NearSevenCatalogData
import Erdos1052Z11NearEightCatalogData
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NearPrefixRankData488

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSixCatalogData
  (nearFivePrimeList nearSixPrimeList near_five_prime_tree_valid near_six_prime_tree_valid)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList near_seven_prime_tree_valid)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList near_eight_prime_tree_valid)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private def primeList (k : ℕ) : List ℕ :=
  match k with
  | 5 => nearFivePrimeList
  | 6 => nearSixPrimeList
  | 7 => nearSevenPrimeList
  | 8 => nearEightPrimeList
  | _ => []

private def weightCheck (row : ℕ × ℕ) : Bool :=
  decide ((2 : ℕ) ^ row.2 ∣ row.1 + 1 ∧ ¬ (2 : ℕ) ^ (row.2 + 1) ∣ row.1 + 1)

/-- Compare keys in order and verify the attached weights in one pass. -/
private def rowsCheck : List (ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | row :: rows, p :: ps => decide (row.1 = p) && (weightCheck row && rowsCheck rows ps)
  | _, _ => false

private theorem weight_eq_of_check {p w : ℕ} (h : weightCheck (p,w) = true) :
    w = padicValNat 2 (p + 1) := by
  change decide ((2 : ℕ) ^ w ∣ p + 1 ∧ ¬ (2 : ℕ) ^ (w + 1) ∣ p + 1) = true at h
  obtain ⟨hDvd, hNoDvd⟩ := of_decide_eq_true h
  have hIff {j : ℕ} :
      (2 : ℕ) ^ j ∣ p + 1 ↔ j ≤ padicValNat 2 (p + 1) :=
    padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero p)
  have hLo := hIff.mp hDvd
  have hHi : ¬ w + 1 ≤ padicValNat 2 (p + 1) := fun hLe => hNoDvd (hIff.mpr hLe)
  omega

private theorem rows_spec {rows : List (ℕ × ℕ)} {ps : List ℕ}
    (h : rowsCheck rows ps = true) :
    rows.map Prod.fst = ps ∧ ∀ row ∈ rows, row.2 = padicValNat 2 (row.1 + 1) := by
  induction rows generalizing ps with
  | nil =>
    cases ps with
    | nil => simp
    | cons p ps => simp [rowsCheck] at h
  | cons head tail ih =>
    cases ps with
    | nil => simp [rowsCheck] at h
    | cons p ps =>
      obtain ⟨hKey, hBoth⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hWeight, hTail⟩ := Bool.and_eq_true_iff.mp hBoth
      obtain ⟨hKeys, hWeights⟩ := ih hTail
      have hKeyEq : head.1 = p := of_decide_eq_true hKey
      refine ⟨congrArg₂ List.cons hKeyEq hKeys, ?_⟩
      intro row hr
      rcases List.mem_cons.mp hr with hEq | hr
      · subst row
        obtain ⟨p,w⟩ := head
        exact weight_eq_of_check hWeight
      · exact hWeights row hr

private theorem rank_five_checked : rowsCheck (nearPrefixRows488 5) (primeList 5) = true := by
  decide +kernel

private theorem rank_six_checked : rowsCheck (nearPrefixRows488 6) (primeList 6) = true := by
  decide +kernel

private theorem rank_seven_checked : rowsCheck (nearPrefixRows488 7) (primeList 7) = true := by
  decide +kernel

private theorem rank_eight_checked : rowsCheck (nearPrefixRows488 8) (primeList 8) = true := by
  decide +kernel

private theorem rank_checked {k : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8) :
    rowsCheck (nearPrefixRows488 k) (primeList k) = true := by
  interval_cases k
  · exact rank_five_checked
  · exact rank_six_checked
  · exact rank_seven_checked
  · exact rank_eight_checked

private theorem row_mem_of_key {k p : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8)
    (hp : p ∈ primeList k) : (p,padicValNat 2 (p + 1)) ∈ nearPrefixRows488 k := by
  obtain ⟨hKeys, hWeights⟩ := rows_spec (rank_checked hkLo hkHi)
  have hpMap : p ∈ (nearPrefixRows488 k).map Prod.fst := hKeys.symm ▸ hp
  obtain ⟨⟨p',w⟩,hFound,hEq⟩ := List.mem_map.mp hpMap
  change p' = p at hEq
  subst p'
  have hWeightEq := hWeights (p,w) hFound
  exact hWeightEq ▸ hFound

theorem near_prefix_row_five_mem_488 {p : ℕ} (hp : p ∈ nearFivePrimeList) :
    (p,padicValNat 2 (p + 1)) ∈ nearPrefixRows488 5 :=
  row_mem_of_key (by decide) (by decide) hp

theorem near_prefix_row_six_mem_488 {p : ℕ} (hp : p ∈ nearSixPrimeList) :
    (p,padicValNat 2 (p + 1)) ∈ nearPrefixRows488 6 :=
  row_mem_of_key (by decide) (by decide) hp

theorem near_prefix_row_seven_mem_488 {p : ℕ} (hp : p ∈ nearSevenPrimeList) :
    (p,padicValNat 2 (p + 1)) ∈ nearPrefixRows488 7 :=
  row_mem_of_key (by decide) (by decide) hp

theorem near_prefix_row_eight_mem_488 {p : ℕ} (hp : p ∈ nearEightPrimeList) :
    (p,padicValNat 2 (p + 1)) ∈ nearPrefixRows488 8 :=
  row_mem_of_key (by decide) (by decide) hp

theorem near_prefix_rows_sorted_488 {k : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8) :
    (nearPrefixRows488 k).Pairwise (fun a b => a.1 ≤ b.1) := by
  apply List.pairwise_map.mp
  rw [(rows_spec (rank_checked hkLo hkHi)).1]
  interval_cases k
  · exact (CoreTree.valid_spec near_five_prime_tree_valid).2.1.imp (fun h => h.le)
  · exact (CoreTree.valid_spec near_six_prime_tree_valid).2.1.imp (fun h => h.le)
  · exact (CoreTree.valid_spec near_seven_prime_tree_valid).2.1.imp (fun h => h.le)
  · exact (CoreTree.valid_spec near_eight_prime_tree_valid).2.1.imp (fun h => h.le)

#print axioms near_prefix_row_five_mem_488
#print axioms near_prefix_row_six_mem_488
#print axioms near_prefix_row_seven_mem_488
#print axioms near_prefix_row_eight_mem_488
#print axioms near_prefix_rows_sorted_488

end OMA.Erdos1052Z11NearPrefixRankData488
