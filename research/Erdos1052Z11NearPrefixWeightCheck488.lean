import Erdos1052Z11NearPrefixWeightCheck488Soundness
import Erdos1052Z11NearPrefixWeightCheck488FirstNearChecked
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherChecked
import Erdos1052Z11NearPrefixWeightCheck488SecondNearChecked
import Erdos1052Z11NearPrefixWeightCheck488SecondFartherChecked

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearPrefixRankData488
  (nearPrefixRows488 nearPrefixHeadFirsts488 nearPrefixHeadSeconds488 nearPrefixHeadRowsAtSecond488)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

theorem near_prefix_nine_weight_le_488 {b c : ℕ} {xs : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hLen : xs.length = 9) (hOrdered : (0 :: xs).IsChain (· < ·))
    (hFirst : xs[0]! ∈ nearPrefixHeadFirsts488 b c)
    (hSecond : xs[1]! ∈ nearPrefixHeadSeconds488 b c xs[0]!)
    (hHead : (xs[2]!, xs[3]!) ∈ nearPrefixHeadRowsAtSecond488 b c xs[0]! xs[1]!)
    (hRows : ∀ i, 4 ≤ i → i < 8 →
      (xs[i]!, padicValNat 2 (xs[i]! + 1)) ∈ nearPrefixRows488 (i + 1))
    (hGate : ∀ i (hi : i < xs.length), farPrefixGate361 (nearPrefixProducts b c (xs.take i))
      (13 - i) xs[i])
    (hZWeight : padicValNat 2 (xs[8]! + 1) ≤ 125) :
    padicValNat 2 (c + 1) + (xs.map (fun x => padicValNat 2 (x + 1))).sum ≤ 488 := by
  have hCheck : nearPrefixProfileCheck488 b c = true := by
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    have hcCases : c = 25364273089539473407 ∨ c = 40509232342592651263 := by
      simpa only [closePrimes, Finset.mem_insert, Finset.mem_singleton] using hc
    rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl
    · exact near_prefix_profile_0_checked_488
    · exact near_prefix_profile_1_checked_488
    · exact near_prefix_profile_2_checked_488
    · exact near_prefix_profile_3_checked_488
  exact near_prefix_nine_weight_le_488_of_check hCheck hb hc hLen hOrdered
    hFirst hSecond hHead hRows hGate hZWeight

#print axioms near_prefix_nine_weight_le_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
