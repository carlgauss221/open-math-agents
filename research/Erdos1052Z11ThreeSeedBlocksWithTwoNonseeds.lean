import Erdos1052Z11FiveBlocksLargeFactors

namespace OMA.Erdos1052Z11ThreeSeedBlocksWithTwoNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11FiveBlocksLargeFactors (seed_blocks_force_large_factors)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)

set_option exponentiation.threshold 512

private theorem remove_nonseeds {T U N : Finset ℕ} {D : List ℕ}
    (hUT : U ⊆ T) (hNT : N ⊆ T \ U) (hPrime : ∀ p ∈ T, p.Prime)
    (hNNo : ∀ p ∈ N, ¬ p ∣ D.prod) (hDvd : D.prod ∣ ∏ p ∈ T, p) :
    U ⊆ T \ N ∧ (D.prod ∣ ∏ p ∈ T \ N, p) ∧
      ((T \ N) \ U).card = T.card - N.card - U.card := by
  have hNSub : N ⊆ T := hNT.trans Finset.sdiff_subset
  have hUS : U ⊆ T \ N := fun p hp =>
    Finset.mem_sdiff.mpr ⟨hUT hp, fun hpN => (Finset.mem_sdiff.mp (hNT hpN)).2 hp⟩
  have hCoprime : D.prod.Coprime (∏ p ∈ N, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hPrime p (hNSub hp)).coprime_iff_not_dvd.mpr (hNNo p hp)).symm
  refine ⟨hUS, hCoprime.dvd_of_dvd_mul_right ?_, ?_⟩
  · rwa [Finset.prod_sdiff hNSub]
  · rw [Finset.card_sdiff_of_subset hUS, Finset.card_sdiff_of_subset hNSub]

/-- Three seed representatives and two primes dividing none of the blocks
give five distinct large primes. -/
theorem three_large_seed_blocks_and_two_nonseeds {T U N : Finset ℕ} {D : List ℕ}
    (hUT : U ⊆ T) (hNT : N ⊆ T \ U) (hPrime : ∀ p ∈ T, p.Prime)
    (hCount : T.card ≤ 16) (hUCard : U.card = 10) (hUProd : (∏ p ∈ U, p) ≤ 10 ^ 266)
    (hNCard : N.card = 2) (hNBig : ∀ p ∈ N, 10 ^ 72 < p)
    (hNNo : ∀ p ∈ N, ¬ p ∣ D.prod) (hDLen : D.length = 3)
    (hDLarge : ∀ a ∈ D, 5 * 10 ^ 395 < a) (hDvd : D.prod ∣ ∏ p ∈ T, p) :
    ∃ H ⊆ T, H.card = 5 ∧ ∀ p ∈ H, 10 ^ 64 ≤ p := by
  obtain ⟨hUS, hDiv, hExterior⟩ := remove_nonseeds hUT hNT hPrime hNNo hDvd
  have hFour : ((T \ N) \ U).card ≤ 4 := by rw [hExterior, hUCard, hNCard]; omega
  have hSize : (∏ p ∈ U, p) * ((10 : ℕ) ^ 64) ^ 2 ≤ 5 * 10 ^ 395 :=
    (Nat.mul_le_mul_right _ hUProd).trans (by decide +kernel)
  obtain ⟨V, hV, hVCard, hVBig⟩ := seed_blocks_force_large_factors (n := 4) (k := 3)
    (K := 10 ^ 64) hUS (fun p hp => hPrime p (Finset.mem_sdiff.mp hp).1)
    hFour hDLen.ge (by decide) hDiv (fun a ha => hSize.trans_lt (hDLarge a ha))
  have hVS : V ⊆ T \ N := hV.trans Finset.sdiff_subset
  have hDisjoint : Disjoint V N := Finset.disjoint_left.mpr fun p hpV hpN =>
    (Finset.mem_sdiff.mp (hVS hpV)).2 hpN
  refine ⟨V ∪ N, Finset.union_subset (hVS.trans Finset.sdiff_subset)
    (hNT.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hDisjoint, hVCard, hNCard]
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hVBig p h).le
    · exact (by decide : (10 : ℕ) ^ 64 ≤ 10 ^ 72).trans (hNBig p h).le

/-- With an eleven-prime prefix, three distinct block representatives
occupy every exterior slot outside the two specified primes. -/
theorem three_seed_blocks_cover_complement_of_two_nonseeds {T U N : Finset ℕ} {D : List ℕ}
    (hUT : U ⊆ T) (hNT : N ⊆ T \ U) (hPrime : ∀ p ∈ T, p.Prime)
    (hCount : T.card ≤ 16) (hUCard : U.card = 11) (hUProd : (∏ p ∈ U, p) ≤ 10 ^ 337)
    (hNCard : N.card = 2) (hNNo : ∀ p ∈ N, ¬ p ∣ D.prod)
    (hDLen : D.length = 3) (hDLarge : ∀ a ∈ D, 5 * 10 ^ 395 < a)
    (hDvd : D.prod ∣ ∏ p ∈ T, p) :
    ∀ p ∈ (T \ U) \ N, p ∣ D.prod := by
  obtain ⟨hUS, hDiv, hExterior⟩ := remove_nonseeds hUT hNT hPrime hNNo hDvd
  have hThree : ((T \ N) \ U).card ≤ 3 := by rw [hExterior, hUCard, hNCard]; omega
  have hSize : (∏ p ∈ U, p) ≤ 5 * 10 ^ 395 := hUProd.trans (by decide +kernel)
  obtain ⟨V, hV, hVCard, hFactors⟩ := separate_list_factors_outside_prefix hUS
    (fun p hp => hPrime p (Finset.mem_sdiff.mp hp).1) hDiv
    (fun a ha => hSize.trans_lt (hDLarge a ha))
  have hFull : V = (T \ N) \ U :=
    Finset.eq_of_subset_of_card_le hV (hThree.trans_eq (hVCard.trans hDLen).symm)
  intro p hp
  obtain ⟨hpTU, hpN⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hpTU
  have hpOut : p ∈ (T \ N) \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpT, hpN⟩, hpU⟩
  exact hFactors p (hFull.symm ▸ hpOut)

#print axioms three_large_seed_blocks_and_two_nonseeds
#print axioms three_seed_blocks_cover_complement_of_two_nonseeds

end OMA.Erdos1052Z11ThreeSeedBlocksWithTwoNonseeds
