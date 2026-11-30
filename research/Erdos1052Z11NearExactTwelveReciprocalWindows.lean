import Erdos1052Z11NearExactTwelveReciprocalArithmetic
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearExactTwelveReciprocalWindows

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11EighthReciprocal
  (ratioGap scoreSum coreBudget critical_extension_gap eighth_critical_score_band)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

/-- Scaled reciprocal budgets for the four enlarged cores. -/
def profileBudget (b c : ℕ) : ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then 94290282170805506 else 241688310920425968
  else
    if c = 25364273089539473407 then 94290292783343612 else 241688321532964074

theorem profile_budget_eq {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    let R := nearPrefixProducts b c []
    0 < R.1 ∧ ratioGap R ≤ 1 / (10 ^ 19 : ℚ) ∧ coreBudget (10 ^ 37) R = profileBudget b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem prefix_num_pos {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (ps : List ℕ) : 0 < (nearPrefixProducts b c ps).1 := by
  induction ps using List.reverseRecOn with
  | nil => exact (profile_budget_eq hb hc).1
  | append_singleton xs x ih =>
    rw [nearPrefixProducts, List.foldl_append]
    exact Nat.mul_pos ih (Nat.succ_pos x)

/-- An eighth prime in its critical interval forces a sum of eight rounded
reciprocals to lie within nine of the budget of the enlarged core. -/
theorem near_eighth_window_scores {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hFloors : ∀ z ∈ [p,q,r,s,t,u,v,w], 41 * 10 ^ 18 ≤ z)
    (hwLower : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) < w)
    (hwUpper : w ≤ criticalLower (nearPrefixProducts b c [p,q,r,s,t,u,v]) (10 ^ 37)) :
    let S := scoreSum (10 ^ 37) [p,q,r,s,t,u,v,w]
    S ≤ profileBudget b c ∧ profileBudget b c ≤ S + 9 := by
  obtain ⟨hA,hG,hBudget⟩ := profile_budget_eq hb hc
  have hwPos := (by decide : 0 < 41 * 10 ^ 18).trans_le (hFloors w (by simp))
  obtain ⟨hFinal,hCritical⟩ := critical_extension_gap
    (prefix_num_pos hb hc [p,q,r,s,t,u,v]) hwPos hwLower hwUpper
  have hBand := eighth_critical_score_band (xs := [p,q,r,s,t,u,v,w]) hA rfl hFloors hG hFinal hCritical
  simpa only [hBudget] using hBand

end OMA.Erdos1052Z11NearExactTwelveReciprocalWindows

#print axioms OMA.Erdos1052Z11NearExactTwelveReciprocalWindows.profile_budget_eq
#print axioms OMA.Erdos1052Z11NearExactTwelveReciprocalWindows.near_eighth_window_scores
