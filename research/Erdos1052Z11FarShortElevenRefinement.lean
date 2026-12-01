import Erdos1052Z11FarShortElevenWindow
import Erdos1052Z11FarShortElevenComposite
import Erdos1052Z11SmallSeedDivisorsAt503And2591
import Erdos1052Z11ElevenHalf613Obstruction
import Erdos1052Z11ElevenHalf641Obstruction
import Erdos1052Z11ElevenHalf827Obstruction
import Erdos1052Z11SmallElevenDivisorsThrough1726

namespace OMA.Erdos1052Z11FarShortElevenRefinement

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarShortElevenWindow (core45_far_high_eleven_half_short farHighElevenHalfPrimes)
open OMA.Erdos1052Z11FarShortElevenComposite (farShortElevenRefinedHalves)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_eleven_half_ne_503)
open OMA.Erdos1052Z11ElevenHalf613Obstruction (core45_eleven_half_ne_613)
open OMA.Erdos1052Z11ElevenHalf641Obstruction (core45_eleven_half_ne_641)
open OMA.Erdos1052Z11ElevenHalf827Obstruction (core45_eleven_half_ne_827)
open OMA.Erdos1052Z11SmallElevenDivisorsThrough1726 (core45_eleven_half_ne_811 core45_eleven_half_ne_839
  core45_eleven_half_ne_863)

/-- The short far catalog can discard the seven half-indices excluded in both cores. -/
theorem core45_far_high_eleven_half_short_refined {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 48494 ≤ padicValNat 2 n →
      n.factorization 11 / 2 ∈ farShortElevenRefinedHalves ∧ n.factorization 11 ≤ 1906 := by
  intro P T hCount hm
  obtain ⟨hOld, hUpper⟩ := core45_far_high_eleven_half_short h hS hm4 he4 hb hCore hAbsent hCount hm
  have hSplit : ∀ t ∈ farHighElevenHalfPrimes, t ∈ farShortElevenRefinedHalves ∨
      t ∈ ([503, 613, 641, 811, 827, 839, 863] : List ℕ) := by decide +kernel
  rcases hSplit _ hOld with hNew | hRemoved
  · exact ⟨hNew, hUpper⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hRemoved
    rcases hRemoved with he | he | he | he | he | he | he
    · exact (core45_eleven_half_ne_503 h hS hm4 he4 hb hCore he).elim
    · exact (core45_eleven_half_ne_613 h hS hm4 he4 hb hCore he).elim
    · exact (core45_eleven_half_ne_641 h hS hm4 he4 hb hCore he).elim
    · exact (core45_eleven_half_ne_811 h hS hm4 he4 hb hCore he).elim
    · exact (core45_eleven_half_ne_827 h hS hm4 he4 hb hCore he).elim
    · exact (core45_eleven_half_ne_839 h hS hm4 he4 hb hCore he).elim
    · exact (core45_eleven_half_ne_863 h hS hm4 he4 hb hCore he).elim

#print axioms core45_far_high_eleven_half_short_refined

end OMA.Erdos1052Z11FarShortElevenRefinement
