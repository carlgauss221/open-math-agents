import Erdos1052Z11FarFourteenCompositeTenthBound
import Erdos1052Z11FarThreeLargeExteriors

namespace OMA.Erdos1052Z11FarFourteenElevenExteriorBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_fourteen_prefix_bounds)
open OMA.Erdos1052Z11FarThreeLargeExteriors (far_three_large_exteriors_after_nine)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)

/-- In the far fourteen-exterior window, eleven exteriors are below the
certified eleventh cutoff, with bounded product and binary successor valuations. -/
theorem far_fourteen_eleven_small_exteriors {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304 := by
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 14 → _
  intro hCount
  obtain ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, _, _, hpBig, hqBig, _, _, _, hrBig, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hLarge : ∃ H ⊆ T, H.card = 3 ∧ ∀ x ∈ H, 10 ^ 39 ≤ x := by
    refine ⟨{p, q, r}, Finset.insert_subset hp
      (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hr)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (show p ∉ ({q, r} : Finset ℕ) by simp [hpq, hrp.symm]),
        Finset.card_pair hrq.symm]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 52).trans hpBig.le
      · exact hqBig.le
      · exact (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrBig.le
  apply (far_fourteen_prefix_bounds h hS hm4 he4 hb hCore hAbsent hCount hLarge).2
  intro U hU hCard hSmall hProd
  exact far_three_large_exteriors_after_nine h hS hm4 he4 hb hCore hAbsent he382
    hCount hU hCard hSmall hProd

end OMA.Erdos1052Z11FarFourteenElevenExteriorBound
