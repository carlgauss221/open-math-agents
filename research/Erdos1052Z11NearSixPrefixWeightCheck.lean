import Erdos1052Z11NearSixPrefixWeightArithmetic
import Batteries.Tactic.OpenPrivate
import Erdos1052Z11NearExactTenPrefixCuts
import Erdos1052Z11NearPrefixRankWeightBoundsFiveAndSix

namespace OMA.Erdos1052Z11NearSixPrefixWeight

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeList nearSixPrimeList)
open OMA.Erdos1052Z11NearPrefixRankWeightBounds (near_six_weight_le_89)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private W headWeight fifthHasRow fifthWindow checkSixthWeight
  from Erdos1052Z11NearSixPrefixWeightArithmetic

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024

private theorem fifth_mem_window {need lo hi w t : ℕ} {tree : FifthWeightTree}
    (hRow : fifthHasRow w t tree = true) (hWeight : need ≤ w) (hLo : lo < t) (hHi : t < hi) :
    (w, t) ∈ fifthWindow need lo hi tree := by
  induction tree with
  | leaf rows =>
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hRow, decide_eq_true ⟨hWeight, hLo, hHi⟩⟩
  | branch maxWeight pivot left right ihLeft ihRight =>
    simp only [fifthHasRow, Bool.and_eq_true, decide_eq_true_eq] at hRow
    obtain ⟨hMax, hSide⟩ := hRow
    simp only [fifthWindow, if_neg (not_lt_of_ge (hWeight.trans hMax))]
    by_cases hLeft : t < pivot
    · rw [if_pos hLeft] at hSide
      have hm := ihLeft hSide
      split
      · exact hm
      · split
        · omega
        · exact List.mem_append_left _ hm
    · rw [if_neg hLeft] at hSide
      have hm := ihRight hSide
      split
      · omega
      · split
        · exact hm
        · exact List.mem_append_right _ hm

private theorem fifth_coverage_checked :
    nearFivePrimeList.all (fun t => fifthHasRow (W t) t fifthWeightTree) = true := by
  decide +kernel

private theorem sixth_coverage_checked :
    nearSixPrimeList.all (fun u =>
      if (2 : ℕ) ^ 43 ∣ u + 1 then largeSixthRows.contains (W u, u) else true) = true := by
  decide +kernel

private theorem successor_weight_lt_of_cut {x cut k : ℕ}
    (hx : x < cut) (hCut : cut < 2 ^ k) : W x < k := by
  by_contra! hWeight
  have hDiv : (2 : ℕ) ^ k ∣ x + 1 := (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  exact hCut.not_ge ((Nat.le_of_dvd (Nat.succ_pos x) hDiv).trans (Nat.succ_le_of_lt hx))

private theorem weight_of_sixth_check {t u cut weight : ℕ}
    (hCheck : checkSixthWeight t cut weight = true)
    (huMem : u ∈ nearSixPrimeList) (htu : t < u) (huHi : u < cut) :
    weight + W u ≤ 285 := by
  let need := 286 - weight
  by_contra! hBad
  have hNeed : need ≤ W u := by dsimp only [need]; omega
  rcases Bool.or_eq_true_iff.mp hCheck with hPower | hRows
  · exact (successor_weight_lt_of_cut huHi (of_decide_eq_true hPower)).not_ge hNeed
  obtain ⟨hHigh, hAll⟩ := Bool.and_eq_true_iff.mp hRows
  have hW : 43 ≤ W u := (of_decide_eq_true hHigh : 43 ≤ need).trans hNeed
  have hDiv : (2 : ℕ) ^ 43 ∣ u + 1 := (pow_dvd_pow 2 hW).trans pow_padicValNat_dvd
  have hHas := List.all_eq_true.mp sixth_coverage_checked u huMem
  rw [if_pos hDiv] at hHas
  have hClose : W u < need ∨ u ≤ t ∨ cut ≤ u :=
    of_decide_eq_true (List.all_eq_true.mp hAll (W u, u) (List.contains_iff_mem.mp hHas))
  omega

private theorem near_weight_products_eq {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (xs : List ℕ) : nearWeightProducts b c xs = nearPrefixProducts b c xs := by
  have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 :=
    (by decide +kernel : ∀ k ∈ partners, k = 57541523965341613 ∨ k = 57541523968855453) b hb
  have hcCases : c = 25364273089539473407 ∨ c = 40509232342592651263 :=
    (by decide +kernel : ∀ k ∈ closePrimes, k = 25364273089539473407 ∨ k = 40509232342592651263) c hc
  have hBase : nearWeightBaseProducts b c = nearProducts b c := by
    rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;> decide +kernel
  unfold nearWeightProducts nearPrefixProducts
  rw [hBase]
  rfl

/-- A verified head check bounds the total weight for every eligible fifth and sixth candidate. -/
theorem near_six_weight_of_head_check {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : nearSixPrefixHeadCheck b c (p,q,r,s) = true)
    (htMem : t ∈ nearFivePrimeList) (huMem : u ∈ nearSixPrimeList)
    (hst : s < t) (htu : t < u)
    (htLo : lowerThreshold (nearPrefixProducts b c [p,q,r,s]) < t)
    (htRel : t < 80 * lowerThreshold (nearPrefixProducts b c [p,q,r,s]) + 1)
    (huRel : u < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r,s,t])) :
    padicValNat 2 (c+1) + padicValNat 2 (p+1) + padicValNat 2 (q+1) + padicValNat 2 (r+1) +
      padicValNat 2 (s+1) + padicValNat 2 (t+1) + padicValNat 2 (u+1) ≤ 285 := by
  let R := nearPrefixProducts b c [p,q,r,s]
  let T := lowerThreshold R
  let weight := headWeight c p q r s
  let need := 197 - weight
  let cut := 80 * T + 1
  change weight + W t + W u ≤ 285
  by_contra! hBad
  have huWeight : W u ≤ 89 := near_six_weight_le_89 huMem
  have hNeed : need ≤ W t := by dsimp only [need]; omega
  have htPow : ¬ cut < 2 ^ need :=
    fun hSmall => (successor_weight_lt_of_cut htRel hSmall).not_ge hNeed
  have htWeightRow := List.all_eq_true.mp fifth_coverage_checked t htMem
  have htWindow := fifth_mem_window htWeightRow hNeed (Nat.max_lt.mpr ⟨hst, htLo⟩) htRel
  change nearSixPrefixTailCheck (nearWeightProducts b c [p,q,r,s]) weight s = true at hCheck
  rw [near_weight_products_eq hb hc] at hCheck
  change (if cut < 2 ^ need then true else
    (fifthWindow need (max s T) cut fifthWeightTree).all fun row =>
      checkSixthWeight row.2 (remainingCountCutoff 8 (extendProducts R row.2))
        (weight + row.1)) = true at hCheck
  rw [if_neg htPow] at hCheck
  have hRow := List.all_eq_true.mp hCheck (W t, t) htWindow
  have hBound := weight_of_sixth_check hRow huMem htu huRel
  omega

end OMA.Erdos1052Z11NearSixPrefixWeight
