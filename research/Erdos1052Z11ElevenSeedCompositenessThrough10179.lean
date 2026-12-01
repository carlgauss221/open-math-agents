import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat1
import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat2
import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat3
import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat4
import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat5
import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat6
import Erdos1052Z11ElevenSeedCompositenessThrough10179Fermat7
import Erdos1052Z11ElevenSeedCompositenessThrough10179Successors
import Erdos1052Z11ElevenSeedSuccessorObstruction

namespace OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179

open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358 (elevenHalvesThrough20358)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenSeedSuccessorObstruction
  (core45_eleven_seed_not_prime_of_forbidden_successor)

private theorem eleven_seed_fermat_of_mem {t : ℕ} (ht : t ∈ elevenFermatHalvesThrough10179) :
    elevenSeedFermatCheck t := by
  simp only [elevenFermatHalvesThrough10179, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [eleven_seed_fermat_1997, eleven_seed_fermat_2207, eleven_seed_fermat_2269,
    eleven_seed_fermat_2657, eleven_seed_fermat_2851, eleven_seed_fermat_2857,
    eleven_seed_fermat_2879, eleven_seed_fermat_2897, eleven_seed_fermat_2939,
    eleven_seed_fermat_2999, eleven_seed_fermat_3163, eleven_seed_fermat_3343,
    eleven_seed_fermat_3347, eleven_seed_fermat_3391, eleven_seed_fermat_3571,
    eleven_seed_fermat_3919, eleven_seed_fermat_3923, eleven_seed_fermat_3931,
    eleven_seed_fermat_4159, eleven_seed_fermat_4201, eleven_seed_fermat_4357,
    eleven_seed_fermat_4441, eleven_seed_fermat_4451, eleven_seed_fermat_4481]

/-- Up to eleven exponent 10179, the normalized eleven seed is composite on the retained catalog. -/
theorem core45_eleven_seed_composite_through_10179 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (ht : n.factorization 11 / 2 ∈ elevenHalvesThrough20358)
    (heHi : n.factorization 11 ≤ 10179) :
    let Y := (1 + (11 : ℕ) ^ n.factorization 11) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let t := n.factorization 11 / 2
  change t ∈ elevenHalvesThrough20358 at ht
  have heEq : 2 * t = n.factorization 11 := by dsimp only [t]; omega
  have hShort : 2 * t ≤ 10179 := heEq.trans_le heHi
  obtain ⟨hLo, hCases⟩ := eleven_compositeness_rows_cover ht hShort
  have hyTwo : 2 < (1 + (11 : ℕ) ^ n.factorization 11) / 122 := by
    simpa only [normalizedElevenSeed, heEq] using two_lt_normalized_eleven_seed hLo
  dsimp only
  refine ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hyTwo, ?_⟩
  rcases hCases with hFermat | ⟨d, hRow⟩
  · simpa only [normalizedElevenSeed, heEq] using
      eleven_seed_not_prime_of_fermat hLo (eleven_seed_fermat_of_mem hFermat)
  · obtain ⟨hd, hdHi, hCoprime, hDvd⟩ := eleven_successor_row_valid hb hShort hRow
    exact core45_eleven_seed_not_prime_of_forbidden_successor h hS hm4 he4 hb hCore hd
      (hdHi.trans (by decide)) hCoprime (by simpa only [normalizedElevenSeed, heEq] using hDvd)

#print axioms core45_eleven_seed_composite_through_10179

end OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179
