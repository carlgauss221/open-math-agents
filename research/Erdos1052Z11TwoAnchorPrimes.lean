import Erdos1052Z11LargePrimeOutsideBoundedPrefix
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoAnchorPrimes

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11LargePrimeOutsideBoundedPrefix (exists_large_factor_outside_prefix)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

private theorem large_factor_with_other_anchor {T U R : Finset ℕ} {A B K L M : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : U ⊆ T) (hAB : A * B ∣ ∏ p ∈ T, p)
    (hNoR : ∀ p ∈ R, ¬ p ∣ A * B) (hCount : ((T \ U) \ R).card ≤ K + 1)
    (hProduct : (∏ p ∈ U, p) ≤ M) (hL : 0 < L)
    (hA : M * L ^ K < A) (hB : M * L ^ K < B) :
    ∃ p ∈ (T \ U) \ R, p ∣ A ∧ L < p := by
  have hAProd : A ∣ ∏ p ∈ T, p := (dvd_mul_right A B).trans hAB
  have hBProd : B ∣ ∏ p ∈ T, p := (dvd_mul_left B A).trans hAB
  have hBAbove : (∏ p ∈ U, p) < B :=
    (hProduct.trans (Nat.le_mul_of_pos_right M (Nat.pow_pos hL))).trans_lt hB
  obtain ⟨q, hq, hqB⟩ := exists_factor_outside_prefix hU hT hBProd hBAbove
  have hqT := (Finset.mem_sdiff.mp hq).1
  have hqR : q ∉ R := fun h => hNoR q h (hqB.trans (dvd_mul_left B A))
  have hqW : q ∈ (T \ U) \ R := Finset.mem_sdiff.mpr ⟨hq, hqR⟩
  have hErase : T \ (U ∪ insert q R) = ((T \ U) \ R).erase q := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hRemaining : (T \ (U ∪ insert q R)).card ≤ K := by
    rw [hErase]
    have hCard := Finset.card_erase_add_one hqW
    omega
  have hCoprime := coprime_of_mul_dvd_prime_product hT hAB
  have hNoAnchor (p : ℕ) (hp : p ∈ insert q R) : ¬ p ∣ A := by
    intro hpA
    rcases Finset.mem_insert.mp hp with hpq | hpR
    · subst p
      exact ((hT q hqT).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpA)) hqB
    · exact hNoR p hpR (hpA.trans (dvd_mul_right A B))
  have hFilteredProduct : (∏ p ∈ U.filter (· ∣ A), p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p _ => Nat.zero_le p) (fun p hp _ => (hT p (hU hp)).pos)).trans hProduct
  obtain ⟨p, hp, hpA, hpBig⟩ := exists_large_factor_outside_prefix hT hU hRemaining
    hNoAnchor hAProd hFilteredProduct hL hA
  rw [hErase] at hp
  exact ⟨p, Finset.mem_of_mem_erase hp, hpA, hpBig⟩

/-- The two blocks leave one large prime each outside the prefix and the excluded set. -/
theorem two_anchor_primes {T U R : Finset ℕ} {A B K L M : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : U ⊆ T) (hAB : A * B ∣ ∏ p ∈ T, p)
    (hNoR : ∀ p ∈ R, ¬ p ∣ A * B) (hCount : ((T \ U) \ R).card ≤ K + 1)
    (hProduct : (∏ p ∈ U, p) ≤ M) (hL : 0 < L)
    (hA : M * L ^ K < A) (hB : M * L ^ K < B) :
    ∃ H ⊆ (T \ U) \ R, H.card = 2 ∧ ∀ p ∈ H, L < p := by
  obtain ⟨u, hu, huA, huBig⟩ :=
    large_factor_with_other_anchor hT hU hAB hNoR hCount hProduct hL hA hB
  have hBA : B * A ∣ ∏ p ∈ T, p := by simpa only [Nat.mul_comm B A] using hAB
  have hNoBA (p : ℕ) (hp : p ∈ R) : ¬ p ∣ B * A := by
    simpa only [Nat.mul_comm B A] using hNoR p hp
  obtain ⟨v, hv, hvB, hvBig⟩ :=
    large_factor_with_other_anchor hT hU hBA hNoBA hCount hProduct hL hB hA
  have huT := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
  have huv : u ≠ v := by
    rintro rfl
    have hCoprime := coprime_of_mul_dvd_prime_product hT hAB
    exact ((hT u huT).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left huA)) hvB
  refine ⟨{u, v}, Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv),
    Finset.card_pair huv, ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact huBig
  · simpa only [Finset.mem_singleton.mp hp] using hvBig

end OMA.Erdos1052Z11TwoAnchorPrimes
