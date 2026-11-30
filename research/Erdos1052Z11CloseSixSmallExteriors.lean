import Erdos1052Z11NearFifthExterior

namespace OMA.Erdos1052Z11CloseSixSmallExteriors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFifthExterior (near_fifth_exterior_bound)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45

/-- A close prime and the five successive exterior primes are all below `22 * 10 ^ 26`. -/
theorem close_six_small_exteriors {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    ∃ U : Finset ℕ, U ⊆ P \ C ∧ U.card = 6 ∧ c ∈ U ∧ ∀ x ∈ U, x < 22 * 10 ^ 26 := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, _, _, _, _, hpq, hqr, hrs, hst, _, htHi, _⟩ :=
    near_fifth_exterior_bound h hS hm4 he4 hb hCore hc hcD
  let xs := [p, q, r, s, t]
  have hxs : ∀ x ∈ xs, x ∈ P \ D := by
    intro x hx
    simp [xs] at hx
    have step {S : Finset ℕ} {y z : ℕ} (hy : y ∈ P \ insert z S) : y ∈ P \ S :=
      Finset.sdiff_subset_sdiff_right P (Finset.subset_insert z S) hy
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact step hq
    · exact step (step hr)
    · exact step (step (step hs))
    · exact step (step (step (step ht)))
  have hcxs : c ∉ xs.toFinset := fun hMem =>
    (Finset.mem_sdiff.mp (hxs c (List.mem_toFinset.mp hMem))).2 (Finset.mem_insert_self c C)
  have hNodup : xs.Nodup := by
    simp [xs]
    omega
  refine ⟨insert c xs.toFinset, Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hcP, hcC⟩) ?_, ?_, Finset.mem_insert_self c xs.toFinset, ?_⟩
  · exact fun x hx => Finset.sdiff_subset_sdiff_right P (Finset.subset_insert c C)
      (hxs x (List.mem_toFinset.mp hx))
  · rw [Finset.card_insert_of_notMem hcxs, List.toFinset_card_of_nodup hNodup]
    rfl
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxc | hx
    · subst x
      exact (by decide +kernel : ∀ a ∈ closePrimes, a < 22 * 10 ^ 26) c hc
    · have hx' := List.mem_toFinset.mp hx
      simp [xs] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.Erdos1052Z11CloseSixSmallExteriors
