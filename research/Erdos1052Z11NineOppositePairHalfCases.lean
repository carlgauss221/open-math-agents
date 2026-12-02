import Erdos1052Z11NineThreeElevenMiddleCatalog
import Erdos1052Z11NineTwoElevenShortBinaryIndex
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11Core45BetterBoundsAtTwenty

namespace OMA.Erdos1052Z11NineOppositePairHalfCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineThreeElevenMiddleRows (middleSophieIndices middle_sophie_index_mem)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

/-- The higher half valuations compatible with the two-binary-child cutoff. -/
def oppositePairHighIndexCandidates : List ℕ :=
  5081 :: middleSophieIndices.filter (fun u => decide (u ≤ 8452))

theorem opposite_pair_high_index_range {u : ℕ} (hu : u ∈ oppositePairHighIndexCandidates) :
    5081 ≤ u ∧ u ≤ 8377 := by
  exact (by decide +kernel : ∀ i ∈ oppositePairHighIndexCandidates, 5081 ≤ i ∧ i ≤ 8377) u hu

/-- After the bound 16906, the earlier divisibility sieves leave 4657 and a
finite list of higher valuations above the small window. -/
theorem core45_nine_opposite_pair_half_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let T := ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))) \
      coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    T.card ≤ 20 → G.card = 9 → m < 16906 →
      u ≤ 4561 ∨ u = 4657 ∨ u ∈ oppositePairHighIndexCandidates := by
  intro T G m u hCount hNine hmHi
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 8452 := by dsimp only [u]; omega
  have hMem := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hMod : u % 8 = 1 ∨ u % 8 = 3 := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  by_cases huShort : u ≤ 5659
  · have hList := nine_two_eleven_short_index_mem hMem huLo huShort hMod
    exact (by decide +kernel : ∀ i ∈ nineTwoElevenShortIndices,
      i ≤ 4561 ∨ i = 4657 ∨ i ∈ oppositePairHighIndexCandidates) u hList
  · have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
    have hMiddle := middle_sophie_index_mem hMem huPrime (by omega) (by omega) hMod
    exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hMiddle, decide_eq_true huHi⟩)))

#print axioms opposite_pair_high_index_range
#print axioms core45_nine_opposite_pair_half_cases

end OMA.Erdos1052Z11NineOppositePairHalfCases
