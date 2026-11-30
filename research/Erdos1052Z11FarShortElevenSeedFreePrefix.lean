import Erdos1052Z11FarPrefixSeedExclusions
import Erdos1052Z11FarNineSmallExteriors

namespace OMA.Erdos1052Z11FarShortElevenSeedFreePrefix

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarPrefixSeedExclusions (far_three_prefix_seed_sources)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)

/-- At the two short eleven exponents, the first three far exteriors are small and seed-free. -/
theorem far_short_eleven_seed_free_prefix {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heCases : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ F ⊆ T, F.card = 3 ∧ ∀ p ∈ F,
      p < 10 ^ 39 ∧ ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  obtain ⟨p, hp, q, hq, r, hr, hpq, hqr, _, _, hThird, hSeed⟩ :=
    far_three_prefix_seed_sources h hS hm4 he4 hb hCore hAbsent
  obtain ⟨U, hU, hUCard, hShort⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  have hRemainPos : 0 < ((U.erase p).erase q).card := by
    have hEraseP : U.card - 1 ≤ (U.erase p).card := Finset.pred_card_le_card_erase
    have hEraseQ : (U.erase p).card - 1 ≤ ((U.erase p).erase q).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hRemainPos
  have hxU : x ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hxT : x ∈ (T.erase p).erase q :=
    (Finset.erase_subset_erase q (Finset.erase_subset_erase p hU)) hx
  have hrShort : r < 10 ^ 39 :=
    (hThird x hxT).trans_lt ((hShort x hxU).trans_le (by decide))
  have hSmall (a : ℕ) (ha : a ∈ ({p, q, r} : Finset ℕ)) : a < 10 ^ 39 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hpq.trans (hqr.trans hrShort)
    · exact hqr.trans hrShort
    · exact hrShort
  have hNoIndex : ¬ (70205454369001058501 : ℕ) ∣ n.factorization 11 := by
    rcases heCases with he382 | he386
    · rw [he382]
      decide +kernel
    · rw [he386]
      decide +kernel
  refine ⟨{p, q, r}, Finset.insert_subset hp
    (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hr)),
    Finset.card_triple_eq_three_iff.mpr ⟨hpq.ne, (hpq.trans hqr).ne, hqr.ne⟩, ?_⟩
  intro a ha
  obtain ⟨hNoBinary, hEleven⟩ := hSeed a ha
  exact ⟨hSmall a ha, hNoBinary, fun hDiv => hNoIndex (hEleven hDiv).2⟩

end OMA.Erdos1052Z11FarShortElevenSeedFreePrefix
