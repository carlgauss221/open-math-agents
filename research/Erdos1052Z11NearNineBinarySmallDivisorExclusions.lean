import Erdos1052Z11NearBinarySmallDivisorData
import Erdos1052Z11NearElevenSmallDivisorObstruction
import Erdos1052Z11Core45BetterBoundsAtTwenty

namespace OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorObstruction
  (core45_near_no_small_nontrivial_seed_divisor_at_twenty)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binary_small_divisor_of_row_check)
open OMA.Erdos1052Z11NearBinarySmallDivisorData (nearBinarySmallDivisorRows)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- Each listed binary half-index has a checked small divisor of its normalized seed. -/
def excludedNearBinaryHalfIndices : List ℕ :=
  nearBinarySmallDivisorRows.indices

theorem excluded_near_binary_half_indices_size :
    excludedNearBinaryHalfIndices.length = 6250 ∧ excludedNearBinaryHalfIndices.Nodup :=
  ⟨nearBinarySmallDivisorRows.indices_length,nearBinarySmallDivisorRows.indices_nodup⟩

/-- The close nine-large profile excludes all checked binary half-indices. -/
theorem core45_near_nine_binary_half_avoids_small_divisor_rows {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 9 →
      (s.Prime ∧ 2503 ≤ s ∧ s ≤ 106835) ∧ s ∉ excludedNearBinaryHalfIndices := by
  intro P T G s hCount hNine
  refine ⟨core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount,?_⟩
  intro hListed
  obtain ⟨⟨i,q⟩,hRow,hEq⟩ := List.mem_map.mp hListed
  let m := padicValNat 2 n
  change m % 4 = 2 at hm4
  change i = m / 2 at hEq
  have hEven : 2 * i = m := by omega
  have hOdd : Odd i := Nat.odd_iff.mpr (by omega)
  obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check
    (nearBinarySmallDivisorRows.checked (i,q) hRow).2.2 hOdd
  have hNo := core45_near_no_small_nontrivial_seed_divisor_at_twenty
    h hS hm4 he4 hb hCore hc hcD hCount hNine q hqLo hqHi
  rw [hEven] at hqDvd
  exact hNo.1 hqDvd

#print axioms excluded_near_binary_half_indices_size
#print axioms core45_near_nine_binary_half_avoids_small_divisor_rows

end OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions
