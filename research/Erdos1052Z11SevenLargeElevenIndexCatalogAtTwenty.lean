import Erdos1052Z11ElevenHalfIndex69679Tail
import Erdos1052Z11NearSevenLargeElevenIndexCatalog
import Erdos1052Z11ShortDivisorOfCompositeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_eleven_half_prime_or_short_product)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
  (nearSevenLargeElevenPrimeIndices core45_eleven_half_prime_mem_through_62317
    near_seven_large_eleven_prime_indices_card)
open OMA.Erdos1052Z11ElevenHalfIndex62317Tail (elevenHalfTailSurvivors62317)
open OMA.Erdos1052Z11ElevenHalfIndex69679Tail
  (elevenHalfTailSurvivors69679 eleven_half_index_cases_through_69679
    eleven_half_tail_lower69679 eleven_half_tail_card69679)
open private legacy_index_lt_61390 from Erdos1052Z11NearSevenLargeElevenIndexCatalog

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The previous universal prime catalog together with the extension needed
for at most twenty exteriors and seven large ones. -/
def sevenLargeElevenPrimeIndicesAtTwenty : Finset ℕ :=
  nearSevenLargeElevenPrimeIndices ∪ elevenHalfTailSurvivors69679.toFinset

/-- Prime eleven half-indices through 69679 satisfy the extended catalog. -/
theorem core45_eleven_half_prime_mem_through_69679 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (htPrime : (n.factorization 11 / 2).Prime) (htHi : n.factorization 11 / 2 ≤ 69679) :
    n.factorization 11 / 2 ∈ sevenLargeElevenPrimeIndicesAtTwenty := by
  by_cases htOld : n.factorization 11 / 2 ≤ 62317
  · exact Finset.mem_union_left _
      (core45_eleven_half_prime_mem_through_62317 h hS hm4 he4 hb hCore htPrime htOld)
  rcases eleven_half_index_cases_through_69679 htPrime (by omega) htHi with htKeep | hWitness
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr htKeep)
  · obtain ⟨d, hd, hdHi, hdDvd⟩ := hWitness
    rw [show 2 * (n.factorization 11 / 2) = n.factorization 11 by omega] at hdDvd
    exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans (by decide +kernel))).2 hdDvd).elim

/-- In the exponent window for seven large exteriors and at most twenty
exteriors, the eleven half-index is listed or is one of the short products. -/
theorem core45_eleven_index_cases_through_139358 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 139358) :
    let t := n.factorization 11 / 2
    (t.Prime ∧ t ∈ sevenLargeElevenPrimeIndicesAtTwenty) ∨
      t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2 := by
  intro t
  have htHi : t ≤ 69679 := by dsimp only [t]; omega
  rcases core45_eleven_half_prime_or_short_product h hS hm4 he4 hb hCore
      (show t < 419 * 191 by omega) with ht | ht
  · exact Or.inl ⟨ht, core45_eleven_half_prime_mem_through_69679 h hS hm4 he4 hb hCore ht htHi⟩
  · exact Or.inr ht

private theorem old_index_le_62317 {t : ℕ} (ht : t ∈ nearSevenLargeElevenPrimeIndices) :
    t ≤ 62317 := by
  rcases Finset.mem_union.mp ht with ht | ht
  · exact (legacy_index_lt_61390 (Finset.mem_sdiff.mp ht).1).le.trans (by decide)
  · have hChecked : (elevenHalfTailSurvivors62317.all fun t => decide (t ≤ 62317)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hChecked t (List.mem_toFinset.mp ht))

/-- The extended catalog has the old 2635 and the new 302 entries. -/
theorem seven_large_eleven_prime_indices_at_twenty_card :
    sevenLargeElevenPrimeIndicesAtTwenty.card = 2937 := by
  have hDisjoint : Disjoint nearSevenLargeElevenPrimeIndices elevenHalfTailSurvivors69679.toFinset :=
    Finset.disjoint_left.mpr fun t ht hTail =>
      (Nat.not_le_of_gt (eleven_half_tail_lower69679 (List.mem_toFinset.mp hTail)))
        (Nat.le_trans (old_index_le_62317 ht) (by decide))
  rw [sevenLargeElevenPrimeIndicesAtTwenty, Finset.card_union_of_disjoint hDisjoint,
    near_seven_large_eleven_prime_indices_card, eleven_half_tail_card69679]

#print axioms core45_eleven_half_prime_mem_through_69679
#print axioms core45_eleven_index_cases_through_139358
#print axioms seven_large_eleven_prime_indices_at_twenty_card

end OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
