import Erdos1052Z11SeedIndexDataBelow3242
import Erdos1052Z11SixLargeElevenCatalogAfter2764
import Erdos1052Z11FastPrimeCheck20538
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedIndexDataBelow3242

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range
    core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)
open private excluded_of_page_zero from Erdos1052Z11SixLargeElevenCatalogAfter2764

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem eleven_prime_window_cases {t : ℕ} (ht : t.Prime) (hLo : 1583 ≤ t)
    (hHi : t < 1621) : t ∈ elevenHalvesBelow3242 ∨ t = 1609 ∨ t = 1619 := by
  have hFast := (fast_prime_check_iff (by omega : 1382 ≤ t) (by omega : t < 20538)).mpr ht
  exact (by decide +kernel : ∀ s ∈ List.range' 1583 38, fastPrimeCheck s = true →
    s ∈ elevenHalvesBelow3242 ∨ s = 1609 ∨ s = 1619)
    t (List.mem_range'_1.mpr ⟨hLo, hHi⟩) hFast

/-- The two other primes in the range have certified small divisors of their
eleven seeds in the existing witness table. -/
theorem eleven_half_mem_below_3242_of_catalog {t : ℕ} (ht : t ∈ elevenSurvivors61390)
    (hLo : 1583 ≤ t) (hHi : t < 1621) : t ∈ elevenHalvesBelow3242 := by
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · have hNear : t ∈ nearSixteenElevenSurvivors :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOld).1).1
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · have hBelow : ∀ s ∈ elevenSurvivors, s < 1583 := by decide +kernel
      exact ((hBelow t hInitial).not_ge hLo).elim
    · obtain ⟨hPrimeMem, hExcluded⟩ := Finset.mem_sdiff.mp hUpper
      have hPrime := (Finset.mem_filter.mp hPrimeMem).2
      rcases eleven_prime_window_cases hPrime hLo hHi with hKeep | rfl | rfl
      · exact hKeep
      · exact (hExcluded (excluded_of_page_zero (row := (1609, 1525333)) (by decide +kernel))).elim
      · exact (hExcluded (excluded_of_page_zero (row := (1619, 77713)) (by decide +kernel))).elim
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

theorem core45_eleven_half_mem_below_3242 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 3166 ≤ n.factorization 11) (heHi : n.factorization 11 < 3242) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      n.factorization 11 / 2 ∈ elevenHalvesBelow3242 := by
  dsimp only
  intro hCount hG
  have hIndex := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  exact eleven_half_mem_below_3242_of_catalog hIndex (by omega) (by omega)

#print axioms eleven_half_mem_below_3242_of_catalog
#print axioms core45_eleven_half_mem_below_3242

end OMA.Erdos1052Z11SeedIndexDataBelow3242
