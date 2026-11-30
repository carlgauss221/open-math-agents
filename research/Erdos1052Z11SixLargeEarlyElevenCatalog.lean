import Erdos1052Z11ExcludeShortElevenAtSixLarge
import Erdos1052Z11SixLargeElevenHalfIndexSieve

namespace OMA.Erdos1052Z11SixLargeEarlyElevenCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge (core45_eleven_ge_838_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (core45_eleven_half_index_mem_at_six_large elevenSurvivors61390
    mem_elevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem early_eleven_catalog {t : ℕ} (ht : t ∈ elevenSurvivors61390)
    (hLo : 419 ≤ t) (hHi : t ≤ 517) :
    2 * t ∈ ({838, 842, 898, 914, 1006} : Finset ℕ) := by
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · have hNear : t ∈ nearSixteenElevenSurvivors :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOld).1).1
    rw [nearSixteenElevenSurvivors] at hNear
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · exact (by
        decide +kernel :
        ∀ q ∈ elevenSurvivors, q ≤ 517 →
          2 * q ∈ ({838, 842, 898, 914, 1006} : Finset ℕ)) t hInitial hHi
    · have hStart := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUpper).1).1).1
      omega
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

/-- In the first exponent window with at most six large exteriors, the
eleven exponent has five possible values. -/
theorem core45_early_eleven_exponents_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≤ 1034 →
      n.factorization 11 ∈ ({838, 842, 898, 914, 1006} : Finset ℕ) := by
  dsimp only
  intro hCount hG heHi
  have heLo := core45_eleven_ge_838_at_six_large h hS hm4 he4 hb hCore hCount hG
  have ht := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hDouble : 2 * (n.factorization 11 / 2) = n.factorization 11 := by omega
  simpa only [hDouble] using early_eleven_catalog ht (by omega) (by omega)

#print axioms core45_early_eleven_exponents_at_six_large

end OMA.Erdos1052Z11SixLargeEarlyElevenCatalog
