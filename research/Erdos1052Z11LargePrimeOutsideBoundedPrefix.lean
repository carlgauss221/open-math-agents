import Erdos1052Z11LargeQuotientFactors

namespace OMA.Erdos1052Z11LargePrimeOutsideBoundedPrefix

open scoped BigOperators

/-- If the product of the eligible prefix primes and the tail floor cannot
reach the divisor, some eligible prime outside the prefix exceeds the floor. -/
theorem exists_large_factor_outside_prefix {T U G : Finset ℕ} {Y L M k : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hU : U ⊆ T) (hCount : (T \ (U ∪ G)).card ≤ k)
    (hNoY : ∀ p ∈ G, ¬ p ∣ Y)
    (hY : Y ∣ ∏ p ∈ T, p)
    (hPrefix : (∏ p ∈ U.filter (· ∣ Y), p) ≤ M)
    (hL : 0 < L) (hSize : M * L ^ k < Y) :
    ∃ q ∈ T \ (U ∪ G), q ∣ Y ∧ L < q := by
  let S := T.filter (· ∣ Y)
  let S₀ := U.filter (· ∣ Y)
  have hS : S ⊆ T := Finset.filter_subset _ _
  have hS₀ : S₀ ⊆ S := Finset.filter_subset_filter _ hU
  have hYDvd : Y ∣ ∏ p ∈ S, p := by
    have hCoprime : Y.Coprime (∏ p ∈ T \ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp hp
      exact ((hPrime p hpT).coprime_iff_not_dvd.mpr
        (fun hd => hpS (Finset.mem_filter.mpr ⟨hpT, hd⟩))).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rwa [Finset.prod_sdiff hS]
  have hRest : S \ S₀ ⊆ T \ (U ∪ G) := by
    intro p hp
    obtain ⟨hpS, hpOut⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hpS
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hIn =>
      (Finset.mem_union.mp hIn).elim
        (fun hpU => hpOut (Finset.mem_filter.mpr ⟨hpU, hpY⟩))
        (fun hpG => hNoY p hpG hpY)⟩
  have hRestCard := (Finset.card_le_card hRest).trans hCount
  by_contra! hBound
  have hRestBound : (∏ p ∈ S \ S₀, p) ≤ L ^ k :=
    (Finset.prod_le_pow_card _ id L fun p hp =>
      hBound p (hRest hp) (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).trans
      (Nat.pow_le_pow_right hL hRestCard)
  have hPos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hPrime p (hS hp)).pos
  have hProd : (∏ p ∈ S, p) ≤ M * L ^ k := by
    rw [← Finset.prod_sdiff hS₀, mul_comm]
    exact Nat.mul_le_mul hPrefix hRestBound
  exact hSize.not_ge ((Nat.le_of_dvd hPos hYDvd).trans hProd)

end OMA.Erdos1052Z11LargePrimeOutsideBoundedPrefix
