import Erdos1052Z11SmallSeedPackingAt3862Window
import Erdos1052Z11Binary7522Blocks
import Erdos1052Z11BinaryBlockWeightsAt7522
import Erdos1052Z11BinaryBoundFromPackedBlocks

namespace OMA.Erdos1052Z11ExcludeBinary7522After3800AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SmallSeedPackingAt3862Window (core45_small_seed_packing_at_7522_3862_window)
open OMA.Erdos1052Z11Binary7522Blocks (binary7522_sophie_blocks)
open OMA.Erdos1052Z11BinaryBlockWeightsAt7522
  (binary7522Plus binary7522Minus binary7522WeightCap binary_7522_block_weights_le)
open OMA.Erdos1052Z11BinaryBoundFromPackedBlocks (core45_binary_power_le_of_packed_blocks)
open OMA.Erdos1052Z11DividedLatticeData2974 (minimumLargeElevenWeightCap2974)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

/-- The packed binary blocks rule out 7522 by the combined successor budget. -/
theorem core45_binary_exponent_ne_7522_after_3800_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 ∈ ([3862, 3898, 3902] : List ℕ)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → m ≠ 7522 := by
  intro P T G m e N hCount hG hOne hm7522
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, hKCap, hLLo, _, hK, _⟩ :=
    core45_small_seed_packing_at_7522_3862_window h hS hm4 he4 hb hCore he hm7522 hCount hG hOne
  change K.card ≤ 5 at hKCap
  change L.card + J.card = K.card at hK
  have hPacked : L.card + J.card ≤ 5 := hK.trans_le hKCap
  have heLo : 175 ≤ e := by
    change e ∈ ([3862, 3898, 3902] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  have hBlocks : (2 ^ padicValNat 2 n + 1) / 5 = binary7522Plus * binary7522Minus ∧
      10 ^ 630 < binary7522Plus ∧ 10 ^ 630 < binary7522Minus ∧
      ¬ binary7522Plus.Prime ∧ ¬ binary7522Minus.Prime := by
    change (2 ^ m + 1) / 5 = binary7522Plus * binary7522Minus ∧ _
    rw [hm7522]
    obtain ⟨hEq, hPlus, hMinus, hnPlus, hnMinus⟩ := binary7522_sophie_blocks
    exact ⟨hEq.symm, hPlus, hMinus, hnPlus, hnMinus⟩
  have hWeights {l a b p q r s t : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 5)
      (hOrientation : (a = binary7522Plus ∧ b = binary7522Minus) ∨
        (a = binary7522Minus ∧ b = binary7522Plus))
      (ha : a = p * s) (hb : b = q * r * t) (hs : s ≤ 10 ^ (45 * l)) (ht : 0 < t)
      (_ : l = 1 → t = 1) (hq : 10 ^ 45 < q) (hr : 10 ^ 45 < r) :
      80 + padicValNat 11 (p + 1) + padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤
        binary7522WeightCap l := by
    exact binary_7522_block_weights_le hl hl' (hOrientation.elim Or.inr Or.inl) ha hb hs ht hq hr
  have hCap (l j : ℕ) (hl : 1 ≤ l) (hSum : l + j ≤ 5) :
      binary7522WeightCap l + minimumLargeElevenWeightCap2974 j ≤ 1385 := by
    have hlHi : l ≤ 5 := by omega
    have hjHi : j ≤ 4 := by omega
    interval_cases l <;> interval_cases j <;> (first | omega | decide)
  have hBound := core45_binary_power_le_of_packed_blocks h hS hm4 he4 hb hCore heLo
    hBlocks hWeights hCap hCount hG hOne hLLo hPacked
  change 2 ^ (m - 384) ≤ 11 ^ 1385 * (2 ^ 14 * 10 ^ 503) at hBound
  change m = 7522 at hm7522
  rw [hm7522] at hBound
  exact (show (11 : ℕ) ^ 1385 * (2 ^ 14 * 10 ^ 503) < 2 ^ (7522 - 384) by decide +kernel).not_ge hBound

#print axioms core45_binary_exponent_ne_7522_after_3800_at_twenty

end OMA.Erdos1052Z11ExcludeBinary7522After3800AtTwenty
