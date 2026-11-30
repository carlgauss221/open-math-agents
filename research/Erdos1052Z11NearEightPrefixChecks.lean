import Erdos1052Z11NearEightPrefixRows

namespace OMA.Erdos1052Z11NearEightPrefixChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts belowSeededCut)
open OMA.Erdos1052Z11NearSixPrefixArithmetic (nearFeasible)
open OMA.Erdos1052Z11NearEightPrefixArithmetic
  (thirdLimit fourthLimit fifthLimit sixthLimit belowSeededTwoCuts)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreCandidates)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

private theorem after_q_checked {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q) :
    checkAfterQ b c p q (extendProducts (extendProducts (nearProducts b c) p) q) = true := by
  exact check_pair hb hc (head_mem hb hc hpCore hpF hqEligible hpq hqF)

private theorem after_r_checked {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q)
    (hrEligible : nearEightEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 5 r) :
    checkAfterR b c p q r (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) = true := by
  have hCheck := after_q_checked hb hc hpCore hpF hqEligible hpq hqF
  rw [checkAfterQ] at hCheck
  exact scan_hit hb hc (by decide) (Bool.and_eq_true_iff.mp hCheck).2
    hqF.1 hqr hrEligible hrF

private theorem after_s_checked {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q)
    (hrEligible : nearEightEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 5 r)
    (hsEligible : nearEightEligible b c 3 {p, q, r} s)
    (hrs : r < s) (hsF : nearFeasible (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 4 s) :
    checkAfterS b c p q r s (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) = true := by
  have hCheck := after_r_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF
  rw [checkAfterR] at hCheck
  exact scan_hit hb hc (by decide) (Bool.and_eq_true_iff.mp hCheck).2
    hrF.1 hrs hsEligible hsF

private theorem after_u_checked {b c p q r s u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q)
    (hrEligible : nearEightEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 5 r)
    (hsEligible : nearEightEligible b c 3 {p, q, r} s)
    (hrs : r < s) (hsF : nearFeasible (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 4 s)
    (huEligible : nearEightEligible b c 4 {p, q, r, s} u)
    (hsu : s < u) (huF : nearFeasible (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) 3 u) :
    checkAfterU (extendProducts (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) u) = true := by
  have hCheck := after_s_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF hsEligible hrs hsF
  rw [checkAfterS] at hCheck
  exact scan_hit hb hc (by decide) (Bool.and_eq_true_iff.mp hCheck).2
    hsF.1 hsu huEligible huF

/-- The third cutoff holds for each ordered feasible prefix. -/
theorem third_cut_check {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q) :
    belowSeededCut (extendProducts (extendProducts (nearProducts b c) p) q) 5 thirdLimit := by
  have hCheck := after_q_checked hb hc hpCore hpF hqEligible hpq hqF
  rw [checkAfterQ] at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1

/-- The fourth cutoff holds for each ordered feasible prefix. -/
theorem fourth_cut_check {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q)
    (hrEligible : nearEightEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 5 r) :
    belowSeededCut (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 4 fourthLimit := by
  have hCheck := after_r_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF
  rw [checkAfterR] at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1

/-- The fifth cutoff holds for each ordered feasible prefix. -/
theorem fifth_cut_check {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q)
    (hrEligible : nearEightEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 5 r)
    (hsEligible : nearEightEligible b c 3 {p, q, r} s)
    (hrs : r < s) (hsF : nearFeasible (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 4 s) :
    belowSeededCut (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) 3 fifthLimit := by
  have hCheck := after_s_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF hsEligible hrs hsF
  rw [checkAfterS] at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1

/-- The sixth cutoff holds for each ordered feasible prefix. -/
theorem sixth_cut_check {b c p q r s u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearEightCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 7 p)
    (hqEligible : nearEightEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 6 q)
    (hrEligible : nearEightEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 5 r)
    (hsEligible : nearEightEligible b c 3 {p, q, r} s)
    (hrs : r < s) (hsF : nearFeasible (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 4 s)
    (huEligible : nearEightEligible b c 4 {p, q, r, s} u)
    (hsu : s < u) (huF : nearFeasible (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) 3 u) :
    belowSeededCut (extendProducts (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) u) 2 sixthLimit ∧
      belowSeededTwoCuts (extendProducts (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) u) (lowerThreshold (extendProducts (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) u) + 1) (10 ^ 90) := by
  have hCheck := after_u_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF hsEligible hrs hsF huEligible hsu huF
  rw [checkAfterU] at hCheck
  exact of_decide_eq_true hCheck

end OMA.Erdos1052Z11NearEightPrefixChecks
