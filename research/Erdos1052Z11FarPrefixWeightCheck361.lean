import Erdos1052Z11FarPrefixWeightCheck361Soundness
import Erdos1052Z11FarPrefixWeightCheck361FirstJoins
import Erdos1052Z11FarPrefixWeightCheck361SecondJoins

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarPrefixRankData361 (farPrefixRows361 farPrefixTailCap361)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

theorem far_prefix_nine_weight_le_361 {b : ℕ} {xs : List ℕ}
    (hb : b ∈ partners)
    (hLen : xs.length = 9) (hOrdered : (0 :: xs).IsChain (· < ·))
    (hRows : ∀ i < 8, (xs[i]!, padicValNat 2 (xs[i]! + 1)) ∈ farPrefixRows361 b (i + 1))
    (hGate : ∀ i < 9, farPrefixGate361 (prefixProducts b (xs.take i)) (14 - i) xs[i]!)
    (hSuffix : ∀ i < 8, ((xs.drop (i + 1)).map (fun x => padicValNat 2 (x + 1))).sum ≤
      farPrefixTailCap361 (i + 1) xs[i]!) :
    (xs.map (fun x => padicValNat 2 (x + 1))).sum ≤ 361 := by
  have hCheck : farPrefixProfileCheck361 b = true := by
    have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hCases with rfl | rfl
    · exact far_prefix_first_profile_checked_361
    · exact far_prefix_second_profile_checked_361
  exact far_prefix_nine_weight_le_361_of_check hCheck hb hLen hOrdered hRows hGate hSuffix

#print axioms far_prefix_nine_weight_le_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
