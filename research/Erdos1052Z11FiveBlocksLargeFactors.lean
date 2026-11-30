import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Erdos1052Z11LargePrimeOutsideBoundedPrefix

namespace OMA.Erdos1052Z11FiveBlocksLargeFactors

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11LargePrimeOutsideBoundedPrefix (exists_large_factor_outside_prefix)

/-- A prime chosen from a block cannot also divide the product of the other blocks. -/
private theorem separate_factor_witnesses {S W : Finset ℕ} {D : List ℕ}
    (hW : W ⊆ S) (hS : ∀ p ∈ S, p.Prime)
    (hDiv : D.prod ∣ ∏ p ∈ S, p) (hWitness : ∀ d ∈ D, ∃ p ∈ W, p ∣ d) :
    ∃ V ⊆ W, V.card = D.length := by
  induction D generalizing S W with
  | nil => exact ⟨∅, Finset.empty_subset _, rfl⟩
  | cons d tail ih =>
    rw [List.prod_cons] at hDiv
    obtain ⟨p, hp, hpd⟩ := hWitness d List.mem_cons_self
    have hpS := hW hp
    have hpPrime := hS p hpS
    have hCoprime : p.Coprime tail.prod :=
      (coprime_of_mul_dvd_prime_product hS hDiv).coprime_dvd_left hpd
    have hTailDiv : tail.prod ∣ ∏ q ∈ S.erase p, q := by
      apply hCoprime.symm.dvd_of_dvd_mul_left
      rw [Finset.mul_prod_erase S (fun q : ℕ => q) hpS]
      exact (dvd_mul_left tail.prod d).trans hDiv
    have hErase : W.erase p ⊆ S.erase p := by
      intro q hq
      obtain ⟨hqNe, hqW⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_erase.mpr ⟨hqNe, hW hqW⟩
    have hTailWitness (a : ℕ) (ha : a ∈ tail) : ∃ q ∈ W.erase p, q ∣ a := by
      obtain ⟨q, hq, hqa⟩ := hWitness a (List.mem_cons_of_mem _ ha)
      have hqp : q ≠ p := by
        rintro rfl
        exact (hpPrime.coprime_iff_not_dvd.mp hCoprime) (hqa.trans (List.dvd_prod ha))
      exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, hqa⟩
    obtain ⟨V, hV, hVCard⟩ := ih hErase
      (fun q hq => hS q (Finset.erase_subset _ _ hq)) hTailDiv hTailWitness
    have hpV : p ∉ V := fun h => Finset.notMem_erase p W (hV h)
    refine ⟨insert p V, Finset.insert_subset hp (hV.trans (Finset.erase_subset _ _)), ?_⟩
    rw [Finset.card_insert_of_notMem hpV, hVCard, List.length_cons]

/-- Each seed block must have an exterior prime above the cutoff if its size
exceeds the prefix product times the maximum contribution of the remaining
exterior slots. The primes supplied by different blocks are distinct. -/
theorem seed_blocks_force_large_factors {S U : Finset ℕ} {D : List ℕ} {K k n : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hOut : (S \ U).card ≤ n)
    (hLen : k ≤ D.length) (hK : 1 ≤ K) (hDiv : D.prod ∣ ∏ p ∈ S, p)
    (hLarge : ∀ d ∈ D, (∏ p ∈ U, p) * K ^ (n - (k - 1)) < d) :
    ∃ H ⊆ S \ U, H.card = k ∧ ∀ p ∈ H, K < p := by
  let W := (S \ U).filter (fun p => K < p)
  have hW : W ⊆ S := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKPow : 1 ≤ K ^ (n - (k - 1)) := Nat.pow_pos hK
  have hAbovePrefix (d : ℕ) (hd : d ∈ D) : (∏ p ∈ U, p) < d := by
    have hBound : (∏ p ∈ U, p) ≤ (∏ p ∈ U, p) * K ^ (n - (k - 1)) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (∏ p ∈ U, p) hKPow
    exact hBound.trans_lt (hLarge d hd)
  have hWitness (a : ℕ) (ha : a ∈ D) : ∃ p ∈ W, p ∣ a := by
    let rest := D.erase a
    have hPair : a * rest.prod ∣ ∏ p ∈ S, p := by
      simpa only [rest, List.prod_erase ha] using hDiv
    have haDvd := (dvd_mul_right a rest.prod).trans hPair
    obtain ⟨V, hV, hVCard, hVDvd⟩ := separate_list_factors_outside_prefix hU hS
      ((dvd_mul_left rest.prod a).trans hPair)
      (fun d hd => hAbovePrefix d (List.mem_of_mem_erase hd))
    have hVSize : k - 1 ≤ V.card := by
      rw [hVCard, show rest.length = D.length - 1 from List.length_erase_of_mem ha]
      omega
    have hRemaining : (S \ (U ∪ V)).card ≤ n - (k - 1) := by
      rw [Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left', Finset.card_sdiff_of_subset hV]
      omega
    have hCoprime := coprime_of_mul_dvd_prime_product hS hPair
    have hNoV (p : ℕ) (hp : p ∈ V) : ¬ p ∣ a := by
      intro hpa
      have hpPrime := hS p (Finset.mem_sdiff.mp (hV hp)).1
      exact (hpPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpa)) (hVDvd p hp)
    have hPrefix : (∏ p ∈ U.filter (· ∣ a), p) ≤ ∏ p ∈ U, p := by
      apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      · intro p _
        exact Nat.zero_le p
      · intro p hp _
        exact (hS p (hU hp)).pos
    obtain ⟨p, hp, hpa, hpLarge⟩ := exists_large_factor_outside_prefix hS hU hRemaining
      hNoV haDvd hPrefix hK (hLarge a ha)
    obtain ⟨hpS, hpOut⟩ := Finset.mem_sdiff.mp hp
    have hpU : p ∈ S \ U :=
      Finset.mem_sdiff.mpr ⟨hpS, fun h => hpOut (Finset.mem_union_left _ h)⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hpU, hpLarge⟩, hpa⟩
  obtain ⟨V, hV, hVCard⟩ := separate_factor_witnesses hW hS hDiv hWitness
  obtain ⟨H, hH, hHCard⟩ := Finset.exists_subset_card_eq (hVCard.symm ▸ hLen : k ≤ V.card)
  exact ⟨H, fun p hp => (Finset.mem_filter.mp (hV (hH hp))).1, hHCard,
    fun p hp => (Finset.mem_filter.mp (hV (hH hp))).2⟩

/-- With at most six exterior slots, five seed blocks above the prefix product
times K squared force five distinct exterior primes above K. -/
theorem five_seed_blocks_force_five_large {S U : Finset ℕ} {D : List ℕ} {K : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hOut : (S \ U).card ≤ 6)
    (hLen : 5 ≤ D.length) (hK : 1 ≤ K) (hDiv : D.prod ∣ ∏ p ∈ S, p)
    (hLarge : ∀ d ∈ D, (∏ p ∈ U, p) * K ^ 2 < d) :
    ∃ H ⊆ S \ U, H.card = 5 ∧ ∀ p ∈ H, K < p :=
  seed_blocks_force_large_factors (n := 6) hU hS hOut hLen hK hDiv hLarge

#print axioms seed_blocks_force_large_factors
#print axioms five_seed_blocks_force_five_large

end OMA.Erdos1052Z11FiveBlocksLargeFactors
