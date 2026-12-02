import Erdos1052Z11NineThreeElevenHighSuccessorData
import Erdos1052Z11NineThreeElevenHighCases
import Erdos1052Z11NineThreeElevenHighCongruences
import Erdos1052Z11NineThreeElevenGap88738
import Erdos1052Z11NineThreeElevenHighNoCongruence

namespace OMA.Erdos1052Z11NineThreeElevenHighClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeElevenHighSuccessorData (core45_nine_three_eleven_high_successor_data)
open OMA.Erdos1052Z11NineThreeElevenHighCases (three_eleven_high_cases)
open OMA.Erdos1052Z11NineThreeElevenHighCongruences
  (three_eleven_high_congruence_both_idle three_eleven_high_congruence_small_idle)
open OMA.Erdos1052Z11NineThreeElevenGap88738 (nine_three_eleven_upper_gap_88738)
open OMA.Erdos1052Z11NineThreeElevenHighNoCongruence
  (nine_three_eleven_high_no_congruence_1500 nine_three_eleven_high_no_congruence_7000)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 460000

/-- With three large eleven factors and two large nonseed primes, a large
binary valuation would force one of two impossible terminal congruences. -/
theorem core45_nine_three_eleven_two_nonseeds_m_lt_19646 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 3 → N.card = 2 → m < 19646 := by
  intro P T G m e E N hCount hNine hE hN
  by_contra! hmLo
  change e % 4 = 2 at he4
  obtain ⟨r, y, z, t, A, D, H, F, _, hyPos, hzPos, htPos, hA, hD, hH, hF,
      hCap, hwLo, hwHi, heHi, hOrder, hje, hke, hhe, hRaw, hy, hz, ht, hR⟩ :=
    core45_nine_three_eleven_high_successor_data h hS hm4 he4 hb hCore hCount hNine hE hN hmLo
  have hGap := nine_three_eleven_upper_gap_88738 heHi he4
  rcases three_eleven_high_cases hyPos hzPos htPos hA hD hH hF hCap hOrder hje hke hhe hwLo
      hRaw hy hz ht hR hGap with hBoth | hSmall
  · have hAF : A * F ≤ 10 ^ 508 := calc
      _ ≤ (A * F) * (D * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hH)
      _ = A * D * H * F := by ring
      _ ≤ _ := hCap
    obtain ⟨x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      three_eleven_high_congruence_both_idle hyPos hAF hy hR hBoth
    exact nine_three_eleven_high_no_congruence_1500 hwLo hwHi hxPos hxCap hvPos hvCap hMod
  · have hAHF : A * H * F ≤ 10 ^ 508 := calc
      _ ≤ (A * H * F) * D := Nat.le_mul_of_pos_right _ hD
      _ = A * D * H * F := by ring
      _ ≤ _ := hCap
    obtain ⟨x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      three_eleven_high_congruence_small_idle htPos hAHF hy ht hR hSmall
    exact nine_three_eleven_high_no_congruence_7000 hwLo hwHi hxPos hxCap hvPos hvCap hMod

#print axioms core45_nine_three_eleven_two_nonseeds_m_lt_19646

end OMA.Erdos1052Z11NineThreeElevenHighClose
