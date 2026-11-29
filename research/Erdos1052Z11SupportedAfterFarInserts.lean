import Erdos1052Z11ThirdExteriorCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SupportedAfterFarInserts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates)
open OMA.Erdos1052Z11SecondCoreMultiplier (shape_in_multipliers)
open OMA.Erdos1052Z11SecondCoreSieve (second_candidate_cases)
open OMA.Erdos1052Z11SuppliesFirstShape (supplies_first_shape)
open OMA.Erdos1052Z11SuppliesFirstSieve (pair_cases)
open private far_floor from Erdos1052Z11SuppliesFirstShape

/-- A bounded successor supported by the original core and earlier far primes
either belongs to the original sieve or supplies the distinguished far prime. -/
theorem supported_cases_after_far_inserts {m e b s : ℕ} {P U : Finset ℕ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hUP : U ⊆ P) (hUFar : U ⊆ farCandidates b)
    (hsP : s ∈ P) (hsOut : s ∉ coreWith2179742219647188991 b ∪ U)
    (hBelow : ∀ u ∈ U, u < s)
    (hFactors : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 →
      t ∈ coreWith2179742219647188991 b ∪ U)
    (hsLo : 58922351164924629224 ≤ s) (hsHi : s < 6700000000000000000000) :
    s ∈ thirdCandidates b ∧ ((∃ u ∈ U, u ∣ s + 1) →
      s = 1149339649797187947661 ∧ 574669824898593973831 ∈ U) := by
  let C := coreWith2179742219647188991 b
  have hsOutC : s ∉ C := fun h => hsOut (Finset.mem_union_left U h)
  by_cases hDiv : ∃ u ∈ U, u ∣ s + 1
  · obtain ⟨u, hu, huDiv⟩ := hDiv
    have huP := hUP hu
    have huFar := hUFar hu
    have hUnique {t : ℕ} (ht : t ∈ U) (htDiv : t ∣ s + 1) : t = u := by
      by_contra hNe
      have hCoprime := (Nat.coprime_primes (hP t (hUP ht)).1 (hP u huP).1).mpr hNe
      have hMul := Nat.le_of_dvd (Nat.succ_pos s) (hCoprime.mul_dvd_of_dvd_of_dvd htDiv huDiv)
      have htLo := far_floor b hb t (hUFar ht)
      have huLo := far_floor b hb u huFar
      exact (by decide : ¬ 58922351164924629223 * 58922351164924629223 ≤ 6700000000000000000000)
        ((Nat.mul_le_mul htLo huLo).trans (hMul.trans (Nat.succ_le_of_lt hsHi)))
    have hsOutU : s ∉ insert u C := by
      intro h
      rcases Finset.mem_insert.mp h with hEq | h
      · exact hsOut (Finset.mem_union_right C (hEq.symm ▸ hu))
      · exact hsOutC h
    have hAllowed (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (ht11 : t ≠ 11)
        (htDiv : t ∣ s + 1) : t ∈ insert u C := by
      rcases Finset.mem_union.mp (hFactors t ht ht2 ht11 htDiv) with hC | hU
      · exact Finset.mem_insert_of_mem hC
      · exact Finset.mem_insert.mpr (Or.inl (hUnique hU htDiv))
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
      supplies_first_shape hP E hm4 he4 hb hCore huP huFar hsP hsOutU hAllowed hsHi huDiv
    have hPair := pair_cases hb huFar (hP s hsP).1 haLo haHi hj hEq (hBelow u hu) hsHi
    have hPairEq : (u, s) = (574669824898593973831, 1149339649797187947661) :=
      Finset.mem_singleton.mp hPair
    have hsEq : s = 1149339649797187947661 := congrArg Prod.snd hPairEq
    have huEq : u = 574669824898593973831 := congrArg Prod.fst hPairEq
    exact ⟨Finset.mem_insert.mpr (Or.inl hsEq), fun _ => ⟨hsEq, huEq ▸ hu⟩⟩
  · have hAllowed (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (ht11 : t ≠ 11)
        (htDiv : t ∣ s + 1) : t ∈ C :=
      (Finset.mem_union.mp (hFactors t ht ht2 ht11 htDiv)).resolve_right
        (fun h => hDiv ⟨t, h, htDiv⟩)
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_multipliers hP E hm4 he4 hb hCore hsP hsOutC hAllowed hsHi
    exact ⟨Finset.mem_insert_of_mem (second_candidate_cases hb (hP s hsP).1 ha hd hEq hsLo hsHi),
      fun h => (hDiv h).elim⟩

end OMA.Erdos1052Z11SupportedAfterFarInserts
