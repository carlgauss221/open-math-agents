import Erdos1052Z11CompositeElevenRankedSupportAtTwenty
import Erdos1052Z11EightLargeHighElevenBinaryCaps

namespace OMA.Erdos1052Z11EightLargeCompositeBinaryCaps

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenRankedSupportAtTwenty
  (core45_composite_eleven_ranked_support_at_twenty)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryCaps
  (core45_eight_large_high_eleven_binary_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants
  (eightLargeHighElevenLower eightLargeHighElevenBinaryCap)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- Binary exponent caps by large eleven-seed factor count in the composite case. -/
def eightLargeCompositeBinaryCap (close : Bool) : ℕ → ℕ
  | 4 => if close then 91426 else 90430
  | 5 => if close then 61754 else 61074
  | _ => 0

/-- Four or five eleven-seed factors leave only three possible distributions
of the other large exteriors. -/
theorem core45_eight_large_composite_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 8 → ¬ t.Prime →
      padicValNat 2 n ≤ eightLargeCompositeBinaryCap true E.card ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) →
          padicValNat 2 n ≤ eightLargeCompositeBinaryCap false E.card) := by
  intro P T G t E hCount hEight hComp
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨_,_,hPart,hBLo,_,_,hNLo,_,_,_⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hEight
  change B.card + E.card + N.card = 8 at hPart
  change 2 ≤ B.card at hBLo
  change 1 ≤ N.card at hNLo
  have hELo : 4 ≤ E.card := (core45_composite_eleven_ranked_support_at_twenty
    h hS hm4 he4 hb hCore hCount hEight.ge hComp).2 hEight
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have htLo := (composite_eleven_half_indices_at_twenty_range t ht).1
  have heLo : 160058 ≤ e := by
    change 80029 ≤ n.factorization 11 / 2 at htLo
    change 160058 ≤ n.factorization 11
    omega
  have hCases :
      (E.card = 4 ∧ B.card = 2 ∧ N.card = 2) ∨
      (E.card = 4 ∧ B.card = 3 ∧ N.card = 1) ∨
      (E.card = 5 ∧ B.card = 2 ∧ N.card = 1) := by omega
  have hCompare (close : Bool) :
      eightLargeHighElevenBinaryCap close N.card B.card ≤
        eightLargeCompositeBinaryCap close E.card := by
    rcases hCases with ⟨hE,hB,hN⟩ | ⟨hE,hB,hN⟩ | ⟨hE,hB,hN⟩ <;>
      rw [hE,hB,hN] <;> cases close <;> decide +kernel
  obtain ⟨_,_,_,_,hNear,hFar⟩ :=
    core45_eight_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hEight
  refine ⟨?_,fun hAbsent => ?_⟩
  · exact (hNear ((by decide : eightLargeHighElevenLower true ≤ 160058).trans heLo)).trans
      (hCompare true)
  · exact (hFar hAbsent
      ((by decide : eightLargeHighElevenLower false ≤ 160058).trans heLo)).trans (hCompare false)

#print axioms core45_eight_large_composite_binary_caps_at_twenty

end OMA.Erdos1052Z11EightLargeCompositeBinaryCaps
