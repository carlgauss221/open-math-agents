import Erdos1052Z11SevenLargeHighElevenBinaryCaps
import Erdos1052Z11SevenLargeSingleNonseedBinaryCapsAtTwenty
import Erdos1052Z11SevenLargeTwoNonseedsLowEleven

namespace OMA.Erdos1052Z11SevenLargeTwoNonseedsBinaryCapsAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeHighElevenBinaryCaps
  (core45_seven_large_high_eleven_binary_caps_at_twenty sevenLargeHighElevenBinaryCap)
open OMA.Erdos1052Z11SevenLargeSingleNonseedBinaryCapsAtTwenty
  (core45_seven_large_single_nonseed_binary_caps_at_twenty)
open OMA.Erdos1052Z11SevenLargeTwoNonseedsLowEleven
  (core45_seven_large_two_nonseeds_refined_binary_caps_at_low_eleven)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

/-- The binary factor count gives a uniform cap with at most two large nonseeds. -/
theorem core45_seven_large_at_most_two_nonseeds_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card ≤ 2 →
      (B.card = 2 ∨ B.card = 3 ∨ B.card = 4) ∧
      m ≤ (if B.card = 2 then 33250 else if B.card = 3 then 49278 else 57290) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        m ≤ (if B.card = 2 then 32934 else if B.card = 3 then 48798 else 56730)) := by
  intro P T G m e B N hCount hG hNHi
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, _, hPart, hBLo, hELo, _, hNLo, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 7 at hPart
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  change 1 ≤ N.card at hNLo
  rcases (show N.card = 1 ∨ N.card = 2 by omega) with hOne | hN
  · exact core45_seven_large_single_nonseed_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hOne
  · have hCases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
    obtain ⟨hLowNear, hLowFar⟩ :=
      core45_seven_large_two_nonseeds_refined_binary_caps_at_low_eleven h hS hm4 he4 hb hCore hCount hG hN
    obtain ⟨hHighNear, hHighFar⟩ :=
      core45_seven_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore
        hCount hG (show 2 ≤ N.card by omega)
    refine ⟨hCases, ?_, ?_⟩
    · by_cases he : e < 4634
      · have hBound : m ≤ 23534 := hLowNear he
        rcases hCases with hCard | hCard | hCard <;> simp [hCard] <;> omega
      · have hBound : m ≤ sevenLargeHighElevenBinaryCap true N.card B.card := hHighNear (by omega)
        rcases hCases with hCard | hCard | hCard <;>
          simp [sevenLargeHighElevenBinaryCap, hN, hCard] at hBound ⊢ <;> omega
    · intro hAbsent
      by_cases he : e < 4590
      · have hBound : m ≤ 23158 := hLowFar hAbsent he
        rcases hCases with hCard | hCard | hCard <;> simp [hCard] <;> omega
      · have hBound : m ≤ sevenLargeHighElevenBinaryCap false N.card B.card :=
          hHighFar hAbsent (by omega)
        rcases hCases with hCard | hCard | hCard <;>
          simp [sevenLargeHighElevenBinaryCap, hN, hCard] at hBound ⊢ <;> omega

#print axioms core45_seven_large_at_most_two_nonseeds_binary_caps_at_twenty

end OMA.Erdos1052Z11SevenLargeTwoNonseedsBinaryCapsAtTwenty
