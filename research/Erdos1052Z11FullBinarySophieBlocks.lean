import Erdos1052Z11FullBinarySophieBlocksCoverage
import Erdos1052Z11FullBinarySophieBlocksPart01
import Erdos1052Z11FullBinarySophieBlocksPart02
import Erdos1052Z11FullBinarySophieBlocksPart03
import Erdos1052Z11FullBinarySophieBlocksPart04
import Erdos1052Z11FullBinarySophieBlocksPart05
import Erdos1052Z11FullBinarySophieBlocksPart06
import Erdos1052Z11FullBinarySophieBlocksPart07
import Erdos1052Z11FullBinarySophieBlocksPart08
import Erdos1052Z11FullBinarySophieBlocksPart09
import Erdos1052Z11FullBinarySophieBlocksPart10
import Erdos1052Z11BinarySeedBlocksBelow3778
import Erdos1052Z11BinarySeedRemainingObstructions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3778 (binary_seed_blocks_below_3778)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data (BinarySeedBlockCheck)
open OMA.Erdos1052Z11BinarySeedRemainingObstructions (core45_binary_blocks_composite_at_remaining_exception)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private theorem new_binary_rows {s : ℕ} (hs : s ∈ newBinaryHalvesAtMostSixLarge) :
    BinarySeedBlockCheck s := by
  simp only [newBinaryHalvesAtMostSixLarge, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [full_binary_row_10529, full_binary_row_10651, full_binary_row_10667, full_binary_row_10889,
    full_binary_row_10891, full_binary_row_10979, full_binary_row_11027, full_binary_row_11321,
    full_binary_row_11939, full_binary_row_11969, full_binary_row_11971, full_binary_row_12043,
    full_binary_row_12161, full_binary_row_12203, full_binary_row_12409, full_binary_row_12457,
    full_binary_row_12539, full_binary_row_12553, full_binary_row_12569, full_binary_row_12713,
    full_binary_row_12763, full_binary_row_12953, full_binary_row_12979, full_binary_row_13003,
    full_binary_row_13009, full_binary_row_13033, full_binary_row_13049, full_binary_row_13121,
    full_binary_row_13163, full_binary_row_13259, full_binary_row_13337, full_binary_row_13457,
    full_binary_row_13619, full_binary_row_13633, full_binary_row_13723, full_binary_row_13763,
    full_binary_row_13841, full_binary_row_13873, full_binary_row_13907, full_binary_row_14057]

/-- With at most eighteen exterior primes and at most six above the large threshold,
the normalized binary seed splits into two composite integers. -/
theorem core45_binary_blocks_composite_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      ∃ A D : ℕ, A * D = (2 ^ padicValNat 2 n + 1) / 5 ∧
        1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  dsimp only
  intro hCount hG
  let s := padicValNat 2 n / 2
  have hm : padicValNat 2 n = 2 * s := by dsimp only [s]; omega
  have hs : s ∈ fullBinaryHalvesAtMostSixLarge :=
    core45_binary_half_mem_full_sophie_catalogue h hS hm4 he4 hb hCore hCount hG
  rw [hm]
  rcases List.mem_append.mp hs with hOld | hNew
  · by_cases hExceptional : s = 3041 ∨ s = 5323
    · exact core45_binary_blocks_composite_at_remaining_exception h hS hm4 he4 hb hCore hm hExceptional
    · obtain ⟨A, D, hProduct, hA, hD, _, hBoth⟩ :=
        binary_seed_blocks_below_3778 h hS hm4 he4 hb hCore hm hOld
      have hGood : s ≠ 3041 ∧ s ≠ 5323 :=
        ⟨fun hs => hExceptional (Or.inl hs), fun hs => hExceptional (Or.inr hs)⟩
      exact ⟨A, D, hProduct, hA, hD, hBoth hGood⟩
  · obtain ⟨hProduct, ⟨hA, hFermatA⟩, hD, hFermatD⟩ := new_binary_rows hNew
    have hNA := not_prime_of_fermat_check (by decide) hA hFermatA
    have hND := not_prime_of_fermat_check (by decide) hD hFermatD
    have hOne : (1 : ℕ) ≤ 3 := by decide
    exact ⟨plusBlock s, minusBlock s, hProduct, hOne.trans_lt hA, hOne.trans_lt hD, hNA, hND⟩

#print axioms core45_binary_blocks_composite_at_most_six_large

end OMA.Erdos1052Z11FullBinarySophieBlocks
