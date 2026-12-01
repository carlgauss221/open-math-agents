import Erdos1052Z11SeedIndexDataBelow3166
import Erdos1052Z11SixLargeElevenCatalogAfter2764
import Erdos1052Z11FastPrimeCheck20538
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedIndexDataBelow3166

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range
    core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenWitnessRows fiveLargeElevenExcludedByDivisor)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)
open private excluded_of_page_zero from Erdos1052Z11SixLargeElevenCatalogAfter2764

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private def nearExcludedRows : List (ℕ × ℕ) :=
  [(1481, 317366453), (1483, 82828517), (1489, 220373), (1523, 62936453),
    (1543, 6173), (1549, 92941), (1553, 30563041), (1567, 6269), (1579, 252641)]

private def extraExcludedRows : List (ℕ × ℕ) :=
  [(1493, 6046339457), (1531, 1618113901), (1571, 8090348369)]

private theorem checked_near_rows :
    ∀ row ∈ nearExcludedRows, row ∈ OMA.Erdos1052Z11NearElevenWitnessPage0.rows := by
  decide +kernel

private theorem checked_extra_rows :
    ∀ row ∈ extraExcludedRows, row ∈ fiveLargeElevenWitnessRows := by decide +kernel

private theorem eleven_prime_window_cases {t : ℕ} (ht : t.Prime) (hLo : 1471 ≤ t)
    (hHi : t < 1583) : t ∈ elevenHalvesBelow3166 ∨
      t ∈ nearExcludedRows.map Prod.fst ∨ t ∈ extraExcludedRows.map Prod.fst := by
  have hFast := (fast_prime_check_iff (by omega : 1382 ≤ t) (by omega : t < 20538)).mpr ht
  exact (by decide +kernel : ∀ s ∈ List.range' 1471 112,
    fastPrimeCheck s = true → s ∈ elevenHalvesBelow3166 ∨
      s ∈ nearExcludedRows.map Prod.fst ∨ s ∈ extraExcludedRows.map Prod.fst)
    t (List.mem_range'_1.mpr ⟨hLo, hHi⟩) hFast

/-- The five eleven indices in the indicated portion of the certified catalog. -/
theorem eleven_half_mem_below_3166_of_catalog {t : ℕ} (ht : t ∈ elevenSurvivors61390)
    (hLo : 1471 ≤ t) (hHi : t < 1583) : t ∈ elevenHalvesBelow3166 := by
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · have hNear : t ∈ nearSixteenElevenSurvivors :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOld).1).1
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · have hBelow : ∀ s ∈ elevenSurvivors, s < 1471 := by decide +kernel
      exact ((hBelow t hInitial).not_ge hLo).elim
    · obtain ⟨hPrimeMem, hExcluded⟩ := Finset.mem_sdiff.mp hUpper
      have hPrime := (Finset.mem_filter.mp hPrimeMem).2
      rcases eleven_prime_window_cases hPrime hLo hHi with hKeep | hNear | hExtra
      · exact hKeep
      · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hNear
        exact (hExcluded (excluded_of_page_zero (checked_near_rows row hRow))).elim
      · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hExtra
        have hDivisor : row.1 ∈ fiveLargeElevenExcludedByDivisor :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, checked_extra_rows row hRow, rfl⟩)
        exact ((Finset.mem_sdiff.mp hOld).2 (Finset.mem_insert_of_mem hDivisor)).elim
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

theorem core45_eleven_half_mem_below_3166 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 2942 ≤ n.factorization 11) (heHi : n.factorization 11 < 3166) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      n.factorization 11 / 2 ∈ elevenHalvesBelow3166 := by
  dsimp only
  intro hCount hG
  have hIndex := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  exact eleven_half_mem_below_3166_of_catalog hIndex (by omega) (by omega)

#print axioms eleven_half_mem_below_3166_of_catalog
#print axioms core45_eleven_half_mem_below_3166

end OMA.Erdos1052Z11SeedIndexDataBelow3166
